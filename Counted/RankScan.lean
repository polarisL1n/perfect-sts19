import Counted.Scan

/-!
# A census of incidence by first eligible rank

The six-bit order table maps a zero-based rank to the original label.
Each site contributes its incidence vector in row one plus its least
legal rank. Row zero contains the singleton counts. Each entry occupies
one base-2^22 digit, independently of the order of the sites.
-/

namespace Counted
namespace Ranked

def label (i : Nat) : Nat :=
  Nat.land (Nat.shiftRight
    0xe58b50c34a2552185cf1c415a19e65b4e276071f080843071cf2aa8d2eae7b699b0d6fb36df88d1952910
    (Nat.mul 6 i)) 63

def eligible (s : Site) (i : Nat) : Bool :=
  block s.board s.i s.j s.k (label i)

/-- The six low bits are zero for an empty prefix and one plus the first
eligible rank otherwise. The high part is a sparse incidence vector. -/
def tagged (p : Nat → Bool) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i a => bif p i then
      let h := bif Nat.beq a 0 then Nat.add i 1 else 0
      Nat.add (Nat.add a h) (Nat.shiftLeft 1 (Nat.add 6 (Nat.mul 22 i)))
    else a) n

def packetAt (s : Site) : Nat :=
  let n := tagged (eligible s) 57
  let x := Nat.shiftRight n 6
  Nat.add (unique x) (Nat.shiftLeft x (Nat.mul 1254 (Nat.land n 63)))

def matrix (xs : List Site) : Nat :=
  xs.foldr (fun s a => Nat.add (packetAt s) a) 0

theorem matrix_append (xs ys : List Site) :
    matrix (xs ++ ys) = matrix xs + matrix ys := by
  induction xs with
  | nil => simp [matrix]
  | cons a xs ih =>
    change packetAt a + matrix (xs ++ ys) = packetAt a + matrix xs + matrix ys
    rw [ih,Nat.add_assoc]

def Done (b : Batch) (z : Nat) : Prop := matrix b.trace.sites = z

theorem Done.pair {a b : Batch} {x y : Nat} (p : Done a x) (q : Done b y) :
    Done (.pair a b) (x + y) := by
  change matrix (a.trace.sites ++ b.trace.sites) = _
  rw [matrix_append,p,q]

def End (a : Input) (i z : Nat) : Prop :=
  matrix ((evaluate a).sites.drop i) = z

theorem merge {a : Input} {i k x y : Nat}
    (head : matrix (((evaluate a).sites.drop i).take k) = x)
    (tail : End a (i + k) y) : End a i (x + y) := by
  unfold End at *
  rw [← head, ← tail, ← List.drop_drop, ← matrix_append, List.take_append_drop]

theorem fromEnd {a : Input} {z : Nat} (p : End a 0 z) :
    Done (.single a) z := by
  simpa only [Done,Batch.trace,End,List.drop_zero] using p

end Ranked
end Counted
