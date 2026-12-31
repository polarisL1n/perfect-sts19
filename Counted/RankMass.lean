import Counted.RankChain

/-!
# The unique assignment attaining all cumulative frequency maxima

Only the order of rejection labels varies. A descent is a separate,
fixed-frequency symbol. The conclusion compares integer masses directly,
without logarithms or assumptions on a prefix code.
-/

namespace Counted.Ranked
open Finset Pricing.Code

def Legal (xs : List Site) (f : Occ xs → Label) : Prop :=
  ∀ r, r ∈ incidence xs (f r)

def chosen (xs : List Site) (f : Occ xs → Label) (U : Finset Label) : Finset (Occ xs) :=
  univ.filter fun r => f r ∈ U

def mass (xs : List Site) (f : Occ xs → Label) (U : Finset Label) :=
  (chosen xs f U).card

def FirstChoice (xs : List Site) (f : Occ xs → Label) : Prop :=
  Legal xs f ∧ ∀ r w, r ∈ incidence xs w → perm.symm (f r) ≤ perm.symm w

/-- At once for every k, the first k frequencies in this order dominate
the total on any k labels of any competing assignment. -/
def Dominant (xs : List Site) (order : Label ≃ Label) (f : Occ xs → Label) : Prop :=
  Legal xs f ∧ ∀ g, Legal xs g → ∀ U : Finset Label,
    mass xs g U ≤ mass xs f ((initial U.card).image order)

variable {xs : List Site} {f g : Occ xs → Label}

theorem choices (nonempty : ∀ r, ∃ w, r ∈ incidence xs w) :
    ∃ f, FirstChoice xs f := by
  have witness (r : Occ xs) : ∃ v, r ∈ incidence xs v ∧
      ∀ w, r ∈ incidence xs w → perm.symm v ≤ perm.symm w := by
    let S := univ.filter fun i : Label => r ∈ incidence xs (perm i)
    have ne : S.Nonempty := by
      obtain ⟨w,hw⟩ := nonempty r
      exact ⟨perm.symm w,mem_filter.mpr ⟨mem_univ _,by simpa using hw⟩⟩
    refine ⟨perm (S.min' ne),(mem_filter.mp (min'_mem S ne)).2,?_⟩
    intro w hw
    rw [Equiv.symm_apply_apply]
    exact min'_le S _ (mem_filter.mpr ⟨mem_univ _,by simpa using hw⟩)
  choose f hf using witness
  exact ⟨f,fun r => (hf r).1,fun r => (hf r).2⟩

theorem mass_subset (hf : Legal xs f) (U : Finset Label) :
    chosen xs f U ⊆ U.biUnion (incidence xs) := by
  intro r hr
  exact mem_biUnion.mpr ⟨f r,(mem_filter.mp hr).2,hf r⟩

theorem mass_le (hf : Legal xs f) (U : Finset Label) :
    mass xs f U ≤ score (incidence xs) U := card_le_card (mass_subset hf _)

theorem leading_iff (k : Nat) (w : Label) :
    w ∈ leading k ↔ (perm.symm w).val < k := by
  rw [leading,mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [Equiv.symm_apply_apply]
    exact (initial_mem _ _).mp hv
  · intro h
    exact ⟨perm.symm w,(initial_mem _ _).mpr h,perm.apply_symm_apply w⟩

theorem saturate (hf : FirstChoice xs f) (k : Nat) :
    mass xs f (leading k) = score (incidence xs) (leading k) := by
  unfold mass score
  apply congrArg card
  refine Subset.antisymm (mass_subset hf.1 _) ?_
  intro r hr
  obtain ⟨w,hw,x⟩ := mem_biUnion.mp hr
  have le : (perm.symm (f r)).val ≤ (perm.symm w).val := hf.2 r w x
  exact mem_filter.mpr ⟨mem_univ _,(leading_iff _ _).mpr
    (lt_of_le_of_lt le ((leading_iff _ _).mp hw))⟩

theorem dominant (all : Levels xs) (te : Tie xs) (hf : FirstChoice xs f) :
    Dominant xs perm f := by
  refine ⟨hf.1,?_⟩
  intro h ok U
  exact (mass_le ok U).trans ((dominates all te U).trans (saturate hf U.card).ge)

theorem dominant_chain (all : Levels xs) (te : Tie xs) (hf : FirstChoice xs f)
    {order : Label ≃ Label} (hg : Dominant xs order g) : order = perm := by
  apply (nested_unique all te order).mp
  intro U
  have limit : U.card ≤ 57 := (card_le_univ _).trans (Fintype.card_fin _).le
  have c := hg.2 f hf.1 (leading U.card)
  rw [leading_card _ limit,saturate hf] at c
  exact (dominates all te U).trans (c.trans (mass_le hg.1 _))

theorem dominant_eq (hf : FirstChoice xs f) (hg : Dominant xs perm g) : g = f := by
  have complete (k : Nat) (le : k ≤ 57) :
      chosen xs g (leading k) = (leading k).biUnion (incidence xs) := by
    apply eq_of_subset_of_card_le (mass_subset hg.1 _)
    have h := hg.2 f hf.1 (leading k)
    rw [leading_card _ le,saturate hf] at h
    exact h
  funext r
  let v := perm.symm (f r)
  have mem : r ∈ chosen xs g (leading (v.val+1)) := by
    rw [complete _ v.isLt]
    exact mem_biUnion.mpr ⟨f r,(leading_iff _ _).mpr (Nat.lt_succ_self _),hf.1 r⟩
  have le := (leading_iff _ _).mp (mem_filter.mp mem).2
  have ge : v.val ≤ (perm.symm (g r)).val := hf.2 r _ (hg.1 r)
  apply perm.symm.injective
  exact Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ le) ge)

theorem unique_majorant (all : Levels xs) (te : Tie xs)
    (nonempty : ∀ r, ∃ w, r ∈ incidence xs w) :
    ∃ f : Occ xs → Label, FirstChoice xs f ∧
      ∀ (order : Label ≃ Label) (g : Occ xs → Label),
        Dominant xs order g ↔ order = perm ∧ g = f := by
  obtain ⟨f,hf⟩ := choices nonempty
  refine ⟨f,hf,?_⟩
  intro order g
  constructor
  · intro hg
    have e := dominant_chain all te hf hg
    subst order
    exact ⟨rfl,dominant_eq hf hg⟩
  · rintro ⟨rfl,rfl⟩
    exact dominant all te hf

end Counted.Ranked
