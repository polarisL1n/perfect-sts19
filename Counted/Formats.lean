import Counted.Seven

/-!
# Local correctness of the two concrete encoders

The undecoded continuation may be any natural number. The finite
table checks are lifted to this statement by masking the read window.
-/

namespace Counted
open Pricing.Code Small
open Sts19 (Decoder compactDecoder eightDecoder)

def push (x n rest : Nat) := x + rest * 2^n

theorem pop {x n : Nat} (h : x < 2^n) (s : Nat) : push x n s >>> n = s := by
  rw [push,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt h,zero_add]

/-- The proof only asks the pivot decoder for the two low nibbles. -/
def Pivots (D : Decoder) : Prop :=
  ∀ (i j : Nat), i < 16 → j < i → ∀ s : Nat, ∃ y : Nat,
    y >>> 7 = s ∧ D.pivot y &&& 15 = i ∧ (D.pivot y >>> 4) &&& 15 = j ∧
    D.afterPivot y = s

structure Format (D : Decoder) (L : Label → Nat) : Prop where
  pair : Pivots D
  child : ∀ s : Nat, ∃ y : Nat, y >>> 2 = s ∧ D.descend y = true ∧ D.afterDescend y = s
  reject : ∀ (w : Label) (s : Nat), ∃ y : Nat, y >>> L w = s ∧
    D.descend y = false ∧ D.witness y = w.val ∧ D.afterWitness y = s

def offset (i j : Nat) := i * (i-1) / 2 + j

theorem pivotBook : ∀ i j : Fin 16, j.val < i.val →
    let r := offset i.val j.val
    r < 128 ∧ compactDecoder.pivot r &&& 15 = i.val ∧
      (compactDecoder.pivot r >>> 4) &&& 15 = j.val := by decide +kernel

private theorem mask (x n : Nat) : x &&& (2^n - 1) = x % 2^n :=
  Nat.and_two_pow_sub_one_eq_mod x n

theorem indexed : Pivots compactDecoder := by
  intro i j hi hj s
  let r := offset i j
  have h := pivotBook ⟨i,hi⟩ ⟨j,lt_trans hj hi⟩ hj
  have hr : r < 128 := h.1
  have lo : ∀ x : Nat, x &&& 127 = x % 128 := fun x => mask x 7
  have e : push r 7 s &&& 127 = r &&& 127 := by
    rw [lo,lo,push,show 2^7 = (128 : Nat) by decide,Nat.add_mul_mod_self_right]
  have pivot : compactDecoder.pivot (push r 7 s) = compactDecoder.pivot r := by
    change Sts19.Compact.pairs >>> (8 * (push r 7 s &&& 127)) =
      Sts19.Compact.pairs >>> (8 * (r &&& 127))
    rw [e]
  have back := pop (n := 7) hr s
  exact ⟨_,back,by rw [pivot]; exact h.2.1,by rw [pivot]; exact h.2.2,back⟩

private theorem child_data (s : Nat) :
    push 0 2 s >>> 2 = s ∧ compactDecoder.descend (push 0 2 s) = true ∧
    compactDecoder.afterDescend (push 0 2 s) = s := by
  have h := pop (x := 0) (n := 2) (by decide) s
  refine ⟨h,?_,h⟩
  change (push 0 2 s &&& 3 == 0) = true
  rw [show push 0 2 s &&& 3 = push 0 2 s % 4 from mask _ 2,push,show 2^2 = (4 : Nat) by decide,Nat.add_mul_mod_self_right]
  decide

private theorem low (x n s : Nat) (h : 4 ≤ n) (k : n ≤ 8) :
    push x n s &&& 255 = push x n (s%16) &&& 255 ∧
    push x n s &&& 3 = push x n (s%16) &&& 3 := by
  have a (z : Nat) : z &&& 255 = z % 256 := mask z 8
  have b (z : Nat) : z &&& 3 = z % 4 := mask z 2
  simp only [a,b,push]
  interval_cases n <;> norm_num <;> omega

private theorem low7 (x n s : Nat) (h : 4 ≤ n) (k : n ≤ 7) :
    push x n s &&& 127 = push x n (s%8) &&& 127 ∧
    push x n s &&& 3 = push x n (s%8) &&& 3 := by
  have a (z : Nat) : z &&& 127 = z % 128 := mask z 7
  have b (z : Nat) : z &&& 3 = z % 4 := mask z 2
  simp only [a,b,push]
  interval_cases n <;> norm_num <;> omega

theorem eight_format : Format eightDecoder width := by
  refine ⟨indexed, fun s => ⟨_, child_data s⟩, ?_⟩
  intro w s
  obtain ⟨h,k,b⟩ := widths w
  have back := pop b s
  obtain ⟨e,f⟩ := low (literal w) (width w) s h k
  let y := push (literal w) (width w) s
  let z := push (literal w) (width w) (s%16)
  have hit := recognition w ⟨s%16,by omega⟩
  have tab : Sts19.Eight.entry y = Sts19.Eight.entry z :=
    congrArg (fun a => Sts19.Eight.actions >>> (10*a)) e
  have ent : Sts19.Eight.entry y % 1024 = w.val + 64*width w := by
    rw [tab,← show Sts19.Eight.entry z &&& 1023 = Sts19.Eight.entry z % 1024 from mask _ 10]
    exact hit.2
  have hw : w.val < 57 := w.isLt
  refine ⟨y,back,?_,?_,?_⟩
  · exact (congrArg (fun a => a == 0) f).trans hit.1
  · change Sts19.Eight.entry y &&& 63 = w.val
    rw [show Sts19.Eight.entry y &&& 63 = _ from mask _ 6]
    omega
  · have len : (Sts19.Eight.entry y >>> 6) &&& 15 = width w := by
      rw [show (Sts19.Eight.entry y >>> 6) &&& 15 = _ from mask _ 4,Nat.shiftRight_eq_div_pow]
      norm_num
      omega
    change y >>> ((Sts19.Eight.entry y >>> 6) &&& 15) = s
    rw [len]
    exact back

theorem seven_format : Format compactDecoder (lengths K) := by
  refine ⟨indexed, fun s => ⟨_, child_data s⟩, ?_⟩
  intro w s
  have h := (by decide +kernel : ∀ i, 4 ≤ lengths K i) w
  have k := within K w
  have back := pop (code7.1 w).2.1 s
  obtain ⟨e,f⟩ := low7 (words7 w) (lengths K w) s h k
  let y := push (words7 w) (lengths K w) s
  let z := push (words7 w) (lengths K w) (s%8)
  have hit := compact_table w ⟨s%8,by omega⟩
  have tab : Sts19.Compact.entry y = Sts19.Compact.entry z :=
    congrArg (fun a => Sts19.Compact.actions >>> (9*a)) e
  have ent : Sts19.Compact.entry y % 512 = w.val + 64*lengths K w := by
    rw [tab,← show Sts19.Compact.entry z &&& 511 = Sts19.Compact.entry z % 512 from mask _ 9]
    exact hit.2
  have hw : w.val < 57 := w.isLt
  refine ⟨y,back,?_,?_,?_⟩
  · exact (congrArg (fun a => a == 0) f).trans hit.1
  · change Sts19.Compact.entry y &&& 63 = w.val
    rw [show Sts19.Compact.entry y &&& 63 = _ from mask _ 6]
    omega
  · have len : (Sts19.Compact.entry y >>> 6) &&& 7 = lengths K w := by
      rw [show (Sts19.Compact.entry y >>> 6) &&& 7 = _ from mask _ 3,Nat.shiftRight_eq_div_pow]
      norm_num
      omega
    change y >>> ((Sts19.Compact.entry y >>> 6) &&& 7) = s
    rw [len]
    exact back

end Counted
