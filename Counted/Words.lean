import Counted.Transport

/-!
# Exact payload lengths of accepted words

A leaf records both lengths including their one-bit terminators.
An interior node adds the lengths of its subbatches. Consequently
a statement about `Recoded` concerns genuine accepted natural numbers,
one for each original board, with no byte alignment or codebook charge.
-/

namespace Counted
open Pricing.Code
open Sts19 (Decoder)

def Size (v n : Nat) : Prop := 2^n ≤ v ∧ v < 2^(n+1)

theorem at_end {z n : Nat} (e : z >>> n = 1) : Size z n := by
  rw [Nat.shiftRight_eq_div_pow] at e
  have lo := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^n)).mp (le_of_eq e.symm)
  have hi := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^n)).mp
    (show z / 2^n < 2 by omega)
  exact ⟨by simpa using lo,by rw [pow_succ,Nat.mul_comm]; exact hi⟩

inductive Recoded (D : Decoder) : Batch → Nat → Nat → Prop
  | record (a : Input) (z i j : Nat)
      (first : Size a.c i) (last : Size z j)
      (before : Sts19.replay (a.t,a.m) a.c = true)
      (after : D.accepts 34 (a.t,a.m) z = true) :
      Recoded D (.single a) (i+1) (j+1)
  | combine {a b : Batch} {i j p q : Nat}
      (l : Recoded D a i j) (r : Recoded D b p q) :
      Recoded D (.pair a b) (i+p) (j+q)

def baseline (b : Batch) :=
  8*b.trace.pivots + b.trace.descents + 7*b.trace.sites.length + b.size

def payload (b : Batch) (L : Label → Nat) (ws : List Label) :=
  7*b.trace.pivots + 2*b.trace.descents + (ws.map L).sum + b.size

variable {D : Decoder} {L : Label → Nat} {b : Batch}

theorem batch_words (spec : Format D L) (direct : Ordered b) (border : b.boundary = true)
    (ws : List Label) (good : List.Forall₂ legal ws b.trace.sites) :
    Recoded D b (baseline b) (payload b L ws) := by
  induction b generalizing ws with
  | single a =>
    change (directed 34 a.t a.m a.c).rem = 1 at direct
    obtain ⟨e,t⟩ := transport spec 34 a.t a.m a.c (fun z => Nat.zero_ne_one (z.symm.trans direct))
    rw [e] at direct t
    have first := at_end (t.before.trans direct)
    obtain ⟨z,len,replay⟩ := t.after ws good 1 Nat.one_ne_zero
    have base : Sts19.replay (a.t,a.m) a.c = true := by
      unfold Sts19.replay
      rw [Bool.and_eq_true]
      refine ⟨border,?_⟩
      rw [run_eq] at direct
      exact Nat.beq_eq.mpr direct
    have recode : D.accepts 34 (a.t,a.m) z = true := by
      unfold Sts19.Decoder.accepts
      rw [Bool.and_eq_true]
      exact ⟨border,Nat.beq_eq.mpr replay⟩
    exact Recoded.record a z _ _ first (at_end len) base recode
  | pair a b left right =>
    change Ordered a ∧ Ordered b at direct
    rw [Batch.boundary,Bool.and_eq_true] at border
    change List.Forall₂ legal ws (a.trace.sites ++ b.trace.sites) at good
    let n := a.trace.sites.length
    have l := left direct.1 border.1 _ (List.forall₂_take_append _ _ _ good)
    have r := right direct.2 border.2 _ (List.forall₂_drop_append _ _ _ good)
    have orig : baseline (.pair a b) = baseline a + baseline b := by
      simp only [baseline,Batch.trace,Batch.size,List.length_append]
      omega
    have target : payload (.pair a b) L ws =
        payload a L (ws.take n) + payload b L (ws.drop n) := by
      have h : (ws.map L).sum = ((ws.take n).map L).sum + ((ws.drop n).map L).sum := by
        rw [← List.sum_append,← List.map_append,List.take_append_drop]
      simp only [payload,Batch.trace,Batch.size]
      omega
    rw [orig,target]
    exact Recoded.combine l r

theorem words (spec : Format D L) (direct : Ordered b) (border : b.boundary = true)
    (f : Index b → Label) (h : Valid b f) :
    Recoded D b (baseline b) (charge b L 2 f) := by
  have support : List.Forall₂ legal (List.ofFn f) b.trace.sites := by
    apply List.forall₂_iff_get.mpr
    refine ⟨List.length_ofFn,?_⟩
    intro i h1 h2
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    exact h ⟨i,h2⟩
  have amount : payload b L (List.ofFn f) = charge b L 2 f := by
    have add : ((List.ofFn f).map L).sum = ∑ i, L (f i) := by
      rw [List.map_ofFn]
      exact (by simp [Finset.sum_eq_multiset_sum,Function.comp_def] :
        (List.ofFn (L ∘ f)).sum = ∑ i, (L ∘ f) i)
    rw [payload,add,charge,Nat.mul_comm 7,Nat.mul_comm 2]
  rw [← amount]
  exact batch_words spec direct border _ support

/-- Only the returned witness changes. The same bits are consumed. -/
def permute (D : Decoder) (e : Label → Label) : Decoder :=
  { D with witness := fun z => if h : D.witness z < 57 then
      (e ⟨D.witness z,h⟩).val else D.witness z }

theorem Format.permute (p : Format D L) (e : Label → Label)
    (inv : ∀ w, e (e w) = w) : Format (Counted.permute D e) (L ∘ e) := by
  refine ⟨p.pair,p.child,?_⟩
  intro w s
  obtain ⟨z,size,h1,h2,h3⟩ := p.reject (e w) s
  refine ⟨z,size,h1,?_,h3⟩
  simp only [Counted.permute,h2]
  rw [dite_eq_left (show (e w).val < 57 from (e w).isLt)]
  exact congrArg Fin.val (inv w)

theorem next8 : Format (permute Sts19.eightDecoder exchange) nextWidth := by
  have e : nextWidth = width ∘ exchange := by
    funext w
    exact (by decide +kernel : ∀ i, nextWidth i = (width ∘ exchange) i) w
  rw [e]
  exact eight_format.permute exchange (by decide +kernel)

open Small in
theorem next7 : Format (permute Sts19.compactDecoder Small.swap) (Small.lengths Small.K') := by
    have e : lengths K' = lengths K ∘ swap := by
      funext w
      exact (by decide +kernel : ∀ i, lengths K' i = (lengths K ∘ swap) i) w
    rw [e]
    exact seven_format.permute swap (by decide +kernel)

def Achieved (b : Batch) :=
  Recoded Sts19.eightDecoder b 21080120 17370718 ∧
  Recoded Sts19.compactDecoder b 21080120 17682430 ∧
  Recoded (permute Sts19.eightDecoder exchange) b 21080120 17371059 ∧
  Recoded (permute Sts19.compactDecoder Small.swap) b 21080120 17683544

theorem achieved (h : Optimum b) (k : Small.Capped b) (direct : Ordered b)
    (border : b.boundary = true) (start : baseline b = 21080120) : Achieved b := by
  obtain ⟨f,ok,cost1⟩ := h.2.1
  obtain ⟨g,valid,cost2⟩ := k.2.2.1
  obtain ⟨u,hu,cost3⟩ := h.2.2.2.2.1
  obtain ⟨v,hv,cost4⟩ := k.2.2.2.2.2.2.1
  unfold Achieved
  rw [← start,← cost1,← cost2,← cost3,← cost4]
  exact ⟨words eight_format direct border f ok,words seven_format direct border g valid,
    words next8 direct border u hu,words next7 direct border v hv⟩

end Counted
