import Counted.Read
import Counted.Arithmetic

/-!
# The prefix-code problem on a batch of archived streams

The cost uses the number of records, pivots, descents and actual rejection
sites read by the instrumented interpreter. Each competitor chooses its
positive-length binary words and one valid short-walk witness at each site.
-/

namespace Counted
open Pricing Pricing.Code Finset

abbrev Index (b : Batch) := Occ b.trace.sites

def Valid (b : Batch) (f : Index b → Label) : Prop :=
  ∀ r, let s := b.trace.sites.get r
       Sts19.block s.board s.i s.j s.k (f r).val = true

def charge (b : Batch) (L : Label → Nat) (d : Nat) (f : Index b → Label) : Nat :=
  b.trace.pivots * 7 + b.trace.descents * d + (∑ r, L (f r)) + b.size

def Reads (b : Batch) : Prop :=
  b.size = 498 ∧ b.trace.pivots = 757602 ∧ b.trace.descents = 757104 ∧
  b.trace.sites.length = 2037386 ∧
  b.Every (fun a => Sts19.replay (a.t,a.m) a.c = true ∧ Sts19.Dead (a.t,a.m))

def Optimum (b : Batch) : Prop :=
  Instantaneous width literal 2 0 ∧
  (∃ f : Index b → Label, Valid b f ∧ charge b width 2 f = 17370718) ∧
  Instantaneous nextWidth (literal ∘ exchange) 2 0 ∧ nextWidth ≠ width ∧
  (∃ f : Index b → Label, Valid b f ∧ charge b nextWidth 2 f = 17371059) ∧
  ∀ (L c : Label → Nat) (d z : Nat), Instantaneous L c d z →
    ∀ f : Index b → Label, Valid b f →
      17370718 ≤ charge b L d f ∧
      (d ≠ 2 ∨ L ≠ width → 17371059 ≤ charge b L d f)

variable {b : Batch}

theorem valid_iff (f : Index b → Label) :
    Valid b f ↔ ∀ r, r ∈ incidence b.trace.sites (f r) := by
  unfold Valid
  simp only [mem_incidence,opts,options_iff]

theorem Checked.reads (q : Checked b 498 757602 757104 2037386 sum349)
    (hb : b.boundary = true) : Reads b :=
  ⟨q.records,q.pivots,q.descents,q.sites,original b q.clean hb⟩

theorem Checked.charge_eq (q : Checked b 498 757602 757104 2037386 sum349)
    (L : Label → Nat) (d : Nat) (f : Index b → Label) :
    charge b L d f = Unbounded.bits L d f := by
  rw [charge,q.pivots,q.descents,q.records]
  rfl

theorem Checked.optimum (q : Checked b 498 757602 757104 2037386 sum349) :
    Optimum b := by
  unfold Optimum
  simp only [valid_iff,q.charge_eq]
  exact q.incidenceLedger.sharp

end Counted
