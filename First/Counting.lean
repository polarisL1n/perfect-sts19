import First.Block

/-!
# Finite counting tools for the exterior-block argument
-/

open scoped Classical
namespace Seed

variable {A B : Type*}

theorem by_fibres [Finite A] [Finite B] {s : Set A} {t : Set B}
    (f : A → B) (maps : ∀ a ∈ s, f a ∈ t) :
    s.ncard = ∑ b ∈ (Set.toFinite t).toFinset, {a | a ∈ s ∧ f a = b}.ncard := by
  rw [Set.ncard_eq_toFinset_card s]
  have hm : Set.MapsTo f (↑(Set.toFinite s).toFinset) (↑(Set.toFinite t).toFinset) := by
    simpa only [Set.Finite.coe_toFinset] using (show Set.MapsTo f s t from fun _ => maps _)
  rw [Finset.card_eq_sum_card_fiberwise hm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext v
  simp

theorem by_constant [Finite A] [Finite B] {s : Set A} {t : Set B}
    (f : A → B) (maps : ∀ a ∈ s, f a ∈ t) (n : ℕ)
    (fib : ∀ b ∈ t, {a | a ∈ s ∧ f a = b}.ncard = n) :
    s.ncard = t.ncard * n := by
  rw [by_fibres f maps]
  calc
    _ = ∑ _b ∈ (Set.toFinite t).toFinset, n :=
      Finset.sum_congr rfl fun b hb => fib b (by simpa using hb)
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card t]

def distinctPairs (U : Set A) := {p : A × A | p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2}

theorem count_pairs [Finite A] (U : Set A) :
    (distinctPairs U).ncard + U.ncard = U.ncard * U.ncard := by
  let delta : A → A × A := fun x => (x,x)
  have eq : (U ×ˢ U) \ (delta '' U) = distinctPairs U := by
    ext ⟨x,y⟩
    simp only [distinctPairs,Set.mem_ofPred_eq,Set.mem_sdiff,Set.mem_prod,Set.mem_image,
               delta,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩,hn⟩
      exact ⟨hx,hy,fun e => hn ⟨x,hx,rfl,e⟩⟩
    · rintro ⟨hx,hy,ne⟩
      exact ⟨⟨hx,hy⟩,fun ⟨_,_,h,g⟩ => ne (h.symm.trans g)⟩
  have sub : delta '' U ⊆ U ×ˢ U := by rintro _ ⟨_,h,rfl⟩; exact ⟨h,h⟩
  have inj : Function.Injective delta := fun _ _ e => congrArg Prod.fst e
  have h := Set.ncard_sdiff_add_ncard_of_subset sub
  rwa [eq,Set.ncard_image_of_injective _ inj,Set.ncard_prod] at h

theorem by_one_or_three [Finite A] [Finite B] {s : Set A} {t : Set B}
    (f : A → B) (maps : ∀ a ∈ s, f a ∈ t)
    (fib : ∀ b ∈ t, let F := {a | a ∈ s ∧ f a = b}; F.ncard = 1 ∨ F.ncard = 3) :
    let c := {p : A × A | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}
    c.ncard + 3 * t.ncard = 3 * s.ncard := by
  intro c
  let g : A × A → B := fun p => f p.1
  have mg : ∀ p ∈ c, g p ∈ t := fun p hp => maps p.1 hp.1
  have fibres : ∀ b, {p | p ∈ c ∧ g p = b} = distinctPairs {a | a ∈ s ∧ f a = b} := by
    intro b
    ext p
    constructor
    · rintro ⟨⟨ha,hb,ne,eq⟩,h⟩
      exact ⟨⟨ha,h⟩,⟨hb,eq.symm.trans h⟩,ne⟩
    · rintro ⟨⟨ha,e⟩,⟨hb,d⟩,ne⟩
      exact ⟨⟨ha,hb,ne,e.trans d.symm⟩,e⟩
  have const : 3 * t.ncard = ∑ _ ∈ (Set.toFinite t).toFinset, 3 := by
    rw [Finset.sum_const,smul_eq_mul,mul_comm,Set.ncard_eq_toFinset_card t]
  rw [by_fibres g mg,const,by_fibres f maps,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [fibres]
  have e := count_pairs {a | a ∈ s ∧ f a = b}
  rcases fib b (by simpa using hb) with h | h <;> rw [h] at e ⊢ <;> omega

end Seed
