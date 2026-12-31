import Counted.Scan

/-!
# Checking the direction of the archived pivots

A seven-bit pivot can index the 120 ordered pairs with first endpoint
larger than the second. The original eight-bit field has no such restriction.
This reader fails at the first pivot outside the codebook.
-/

namespace Counted

def directed (fuel : Nat) : Nat → Nat → Nat → Walk :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Walk) (fun _ _ _ => done 0)
    (fun _ child t m c =>
     let i := Nat.add (Nat.land c 15) 1
     let j := Nat.add (Nat.land (Nat.shiftRight c 4) 15) 1
     bif Nat.blt j i then
       bif m.testBit (pos i j) then done 0 else
         node (scan child t m i j 16 (cand m i j) (Nat.shiftRight c 8))
     else done 0) fuel

def Ordered : Batch → Prop
  | .single a => (directed 34 a.t a.m a.c).rem = 1
  | .pair a b => Ordered a ∧ Ordered b

theorem Ordered.both {a b : Batch} (h : Ordered a) (k : Ordered b) :
    Ordered (.pair a b) := ⟨h, k⟩

theorem Ordered.one {a : Input} (h : (directed 34 a.t a.m a.c).rem = 1) :
    Ordered (.single a) := h

end Counted
