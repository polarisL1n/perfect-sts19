import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven.Engine

/-!
# A refutation interpreter independent of the coding convention

The search invariant and the local obstruction test come from the upstream
Engine.lean. The interpreter here generalizes its two nested loops. All six
methods of the decoder are arbitrary total functions. For example a malformed
code may repeat the input forever in a mathematical model without fuel. No
prefix, injectivity, monotonicity or progress hypothesis occurs below.

The recursion consumes fuel, not a proof that a stream is well formed. The
selected pivot is masked to two outside points. The candidate mask and the
short-cycle test are always computed by the verifier.
-/

namespace Sts19

structure Decoder where
  /-- Two packed four-bit pivot coordinates, numbered from zero. -/
  pivot : Nat → Nat
  afterPivot : Nat → Nat
  descend : Nat → Bool
  afterDescend : Nat → Nat
  witness : Nat → Nat
  afterWitness : Nat → Nat

namespace Decoder

variable (D : Decoder)

/-- Inspect a pivot's remaining candidates. Zero is the failure sentinel. -/
def scan (run : Nat → Nat → Nat → Nat) (t m i j : Nat) (fuel : Nat) :
    Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
   (fun _ loop s c =>
    bif Nat.beq s 0 then c else
    let k := top s
    let r := bif D.descend c then
       run (Nat.lor t (link i j k)) (Nat.lor m (mark i j k)) (D.afterDescend c)
      else bif block t i j k (D.witness c) then D.afterWitness c else 0
    bif Nat.beq r 0 then 0 else loop (Nat.xor s (Nat.shiftLeft 1 k)) r) fuel

/-- A zero-fuel call rejects even when the candidate set would be empty. -/
def run (fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0)
    (fun _ child t m c =>
     let pair := D.pivot c
     let i := Nat.add (Nat.land pair 15) 1
     let j := Nat.add (Nat.land (Nat.shiftRight pair 4) 15) 1
     bif m.testBit (pos i j) then 0 else
       D.scan child t m i j 16 (cand m i j) (D.afterPivot c)) fuel

theorem scan_succ (f : Nat → Nat → Nat → Nat) (t m i j n s c : Nat) :
    D.scan f t m i j (n+1) s c =
    (bif s == 0 then c else
     let k := top s
     let r := bif D.descend c then
        f (t ||| link i j k) (m ||| mark i j k) (D.afterDescend c)
       else bif block t i j k (D.witness c) then D.afterWitness c else 0
     bif r == 0 then 0 else D.scan f t m i j n (s ^^^ (1 <<< k)) r) := rfl

theorem run_succ (n t m c : Nat) : D.run (n+1) t m c =
    (let i := (D.pivot c &&& 15) + 1
     let j := ((D.pivot c >>> 4) &&& 15) + 1
     bif m.testBit (pos i j) then 0 else
       D.scan (D.run n) t m i j 16 (cand m i j) (D.afterPivot c)) := rfl

/-- A surviving true value prevents successful exhaustion of the mask.
The proof uses the predicate supplied by Engine, with an arbitrary child
interpreter and no constraint on the way the stream is advanced. -/
theorem scan_zero {F : Table} {f : Nat → Nat → Nat → Nat} {t m i j k : Nat}
    (hv : Sound F f) (ht : Fits F t) (hm : Closed F m) (hf : Full m)
    (h : Tri F i j k) (n s data : Nat) (hs : s.testBit k = true) :
    D.scan f t m i j n s data = 0 := by
  induction n generalizing s data with
  | zero => rfl
  | succ n ih =>
    have hn : s ≠ 0 := by rintro rfl; simp at hs
    simp only [scan_succ, cond_eq_ite, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, ↓reduceIte]
    by_cases hk : top s = k
    · rw [hk]
      simp only [h.no_block ht, Bool.false_eq_true, ↓reduceIte,
        hv (ht.add h.fits) (hm.add h) hf.add, ite_self, beq_self_eq_true]
    · exact ite_eq_left_iff.mpr (fun _ => ih _ _ (keep_bit hs hk))

/-- The universal soundness property applies even to decoders with
contradictory fields and to every choice of the fuel bound. -/
theorem run_zero (F : Table) (n : Nat) : Sound F (D.run n) := by
  induction n with
  | zero => intros t m _ _ _ data; rfl
  | succ n ih =>
    intro t m ht hm hf data
    let x := (D.pivot data &&& 15) + 1
    let y := ((D.pivot data >>> 4) &&& 15) + 1
    have hx : Out x := nibble _
    have hy : Out y := nibble _
    simp only [run_succ, cond_eq_ite]
    split
    · rfl
    next hn =>
      have he : Clear m x y := Bool.eq_false_iff.mpr hn
      obtain ⟨hne,hxk,hyk⟩ := hm hx.pt hy.pt he
      have hp := (F.pair hx.pt hy.pt hne).1
      exact D.scan_zero ih ht hm hf ⟨hx.pt, hy.pt, hp, hne, rfl⟩ _ _ _
        (cand_ok hxk hyk (hf hx hp hxk))

def accepts (n : Nat) (s : Nat × Nat) (data : Nat) : Bool :=
  Nat.beq (Nat.land s.2 border) border && Nat.beq (D.run n s.1 s.2 data) 1

theorem sound {s : Nat × Nat} (n data : Nat) (h : D.accepts n s data = true) : Dead s := by
  intro G ht hm
  change ((s.2 &&& border == border) && (D.run n s.1 s.2 data == 1)) = true at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  have h0 := D.run_zero G n ht hm (full_of_border h.1) data
  exact Nat.zero_ne_one (h0.symm.trans h.2)

/-- The old suffix layout is a special case. -/
def legacy : Decoder where
  pivot c := c
  afterPivot c := Nat.shiftRight c 8
  descend c := Nat.beq (Nat.land c 1) 0
  afterDescend c := Nat.shiftRight c 1
  witness c := Nat.land (Nat.shiftRight c 1) 63
  afterWitness c := Nat.shiftRight c 7

/-- No stream-level argument is required to recover the original interpreter. -/
theorem legacy_eq (n : Nat) : legacy.run n = verify n := rfl

end Decoder
end Sts19
