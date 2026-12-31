import Counted.Scan

/-!
# An auxiliary 64-bin histogram

Only six labels can matter at the contested price for length-limited
coding. This separate reduction rereads the same occurrences, testing
just those labels. Histogram indices are in little-endian order.
-/

namespace Counted
namespace Small

def index (a b c d e f : Bool) : Nat :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat

def pattern (s : Site) : Nat :=
  let legal := block s.board s.i s.j s.k
  index (legal 16) (legal 17) (legal 18) (legal 35) (legal 36) (legal 37)

def hist (xs : List Site) : Nat :=
  xs.foldr (fun s a => Nat.add (power (pattern s)) a) 0

theorem hist_append (xs ys : List Site) :
    hist (xs ++ ys) = hist xs + hist ys := by
  induction xs with
  | nil => simp [hist]
  | cons a xs ih =>
    change power (pattern a) + hist (xs ++ ys) = power (pattern a) + hist xs + hist ys
    rw [ih,Nat.add_assoc]

def Done (b : Batch) (z : Nat) : Prop := hist b.trace.sites = z

theorem Done.pair {a b : Batch} {x y : Nat} (p : Done a x) (q : Done b y) :
    Done (.pair a b) (x + y) := by
  change hist (a.trace.sites ++ b.trace.sites) = _
  rw [hist_append,p,q]

def End (a : Input) (i z : Nat) : Prop :=
  hist ((evaluate a).sites.drop i) = z

theorem merge {a : Input} {i k x y : Nat}
    (head : hist (((evaluate a).sites.drop i).take k) = x)
    (tail : End a (i + k) y) : End a i (x + y) := by
  unfold End at *
  rw [← head, ← tail, ← List.drop_drop, ← hist_append, List.take_append_drop]

theorem fromEnd {a : Input} {z : Nat} (p : End a 0 z) :
    Done (.single a) z := by
  simpa only [Done,Batch.trace,End,List.drop_zero] using p

end Small
end Counted
