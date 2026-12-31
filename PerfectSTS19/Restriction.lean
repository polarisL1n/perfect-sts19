import PerfectSTS19.Obstructions

/-!
# Restriction to the blocks meeting a chosen block

Every actual block admits an ordering. The resulting three matchings form a
seed on the complement. An occupied two-link component cannot disappear in
a perfect completion. This module is independent of the certificate search.
-/

open Sum SimpleGraph
open scoped Classical

universe u v

namespace Seed

namespace Triple

variable {X : Type u} {V : Type v} (S : Triple X) (D : SteinerTripleSystem V)

/-- An embedding which respects all specified blocks. -/
def Realizes (e : Point X ↪ V) : Prop :=
  ∀ a b c, S.link a b c → D.third (e a) (e b) = e c

theorem noShort_of_perfect [Finite X] [Finite V] (hp : D.Perfect)
    (hsize : Nat.card X = Nat.card V - 3) (e : Point X ↪ V) (he : S.Realizes D e) :
    S.NoShort := by
  intro a b hab U hu ha hb
  have hab' := e.injective.ne hab
  let T := e '' U
  have hcl : ∀ z ∈ T, D.third (e a) z ∈ T ∧ D.third (e b) z ∈ T := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,haw⟩ := ha v hv
    obtain ⟨t,ht,hbt⟩ := hb v hv
    exact ⟨⟨w,hw,(he _ _ _ haw).symm⟩,⟨t,ht,(he _ _ _ hbt).symm⟩⟩
  have h₁ : e a ∉ T := by
    rintro ⟨x,hx,hax⟩
    exact ha.away (e.injective hax ▸ hx)
  have h₂ : e b ∉ T := by
    rintro ⟨x,hx,hbx⟩
    exact hb.away (e.injective hbx ▸ hx)
  have hs : T ⊆ D.outside (e a) (e b) := by
    intro z hz
    apply D.mem_outside.mpr
    refine ⟨fun h => h₁ (h ▸ hz),fun h => h₂ (h ▸ hz),?_⟩
    rintro rfl
    exact h₂ (D.third_inv (e a) (e b) ▸ (hcl _ hz).1)
  let R : Set (D.outside (e a) (e b)) := {w | w.val ∈ T}
  have hc : (D.links hab').Closed R := fun w hw => hcl w.val hw
  have hc' := (D.perfect_iff_connected.mp hp) _ _ hab'
  obtain ⟨z,hz⟩ := hu.image e
  have hr : D.outside (e a) (e b) ⊆ T := by
    intro w hw
    exact (D.links hab').closed_reachable hc (x := ⟨z,hs hz⟩) hz
      (hc'.preconnected _ ⟨w,hw⟩)
  have hn := Set.ncard_le_ncard hr
  rw [show T = e '' U from rfl,Set.ncard_image_of_injective _ e.injective,
    ← Nat.card_coe_set_eq,D.outside_card hab',← hsize] at hn
  exact hn

end Triple

/-- The ordered points of a distinguished block. -/
structure Frame {V : Type u} (D : SteinerTripleSystem V) where
  c : Colour ↪ V
  complete : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → D.third (c i) (c j) = c k

namespace Frame

variable {V : Type u} {D : SteinerTripleSystem V}

theorem of_block {B : Finset V} (hB : B ∈ D.blocks) :
    ∃ F : Frame D, Set.range F.c = (B : Set V) := by
  let E : Colour ≃ (B : Type u) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans (D.size _ hB))).symm
  let c : Colour ↪ V := E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hm : ∀ i, c i ∈ B := fun i => (E i).property
  have hr : ∀ x ∈ B, ∃ i, c i = x := by
    intro x hx
    obtain ⟨i,hi⟩ := E.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have hc : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → D.third (c i) (c j) = c k := by
    intro i j k hij hik hjk
    have he : ({c i,c j,c k} : Finset V) = B := by
      apply Finset.Subset.antisymm
      · simp [Finset.insert_subset_iff,hm]
      · intro x hx
        obtain ⟨l,rfl⟩ := hr x hx
        rcases three i j k hij hik hjk l with rfl | rfl | rfl <;> simp
    exact (D.block_iff (c.injective.ne hij)).mp (he.symm ▸ hB)
  refine ⟨⟨c,hc⟩,?_⟩
  ext x
  exact ⟨by rintro ⟨i,rfl⟩; exact hm i,hr x⟩

variable (F : Frame D)

def outside : Set V := (Set.range F.c)ᶜ

theorem size [Finite V] : Nat.card F.outside = Nat.card V - 3 := by
  have hn := Set.ncard_compl_add_ncard (Set.range F.c)
  have hc : (Set.range F.c).ncard = 3 := by
    rw [← Set.image_univ,Set.ncard_image_of_injective _ F.c.injective,Set.ncard_univ]
    simp [Colour]
  rw [hc] at hn
  rw [Nat.card_coe_set_eq,outside]
  omega

theorem exterior (x : F.outside) (i : Colour) : x.val ≠ F.c i :=
  fun h => x.property ⟨i,h.symm⟩

theorem mate_mem (i : Colour) (x : F.outside) : D.third (F.c i) x.val ∈ F.outside := by
  rintro ⟨j,hj⟩
  have hij : i ≠ j := by
    rintro rfl
    exact (D.third_spec (F.exterior x _).symm).1 hj.symm
  have other : ∀ i j : Colour, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide +kernel
  obtain ⟨k,hik,hjk⟩ := other i j hij
  apply F.exterior x k
  exact (D.third_inv (F.c i) x.val).symm.trans
    ((congrArg (D.third (F.c i)) hj.symm).trans (F.complete hij hik hjk))

noncomputable def seed : Triple F.outside where
  mate i x := ⟨D.third (F.c i) x.val,F.mate_mem i x⟩
  inv i x := Subtype.ext (D.third_inv (F.c i) x.val)
  ne i x := fun he => (D.third_spec (F.exterior x i).symm).2.1 (congrArg Subtype.val he)
  disjoint := by
    intro i j hij x he
    have hv : D.third (F.c i) x.val = D.third (F.c j) x.val := congrArg Subtype.val he
    rw [D.third_comm (F.c i),D.third_comm (F.c j)] at hv
    exact hij (F.c.injective ((D.third_inv x.val _).symm.trans
      ((congrArg (D.third x.val) hv).trans (D.third_inv x.val _))))

def label : Point F.outside ↪ V where
  toFun := Sum.elim F.c Subtype.val
  inj' := by
    rintro (i|x) (j|y) e
    · exact congrArg inl (F.c.injective e)
    · exact ((F.exterior y i).symm e).elim
    · exact (F.exterior x j e).elim
    · exact congrArg inr (Subtype.ext e)

theorem realizes : F.seed.Realizes D F.label := by
  rintro (i|x) (j|y) (k|z) h
  · exact F.complete h.1 h.2.1 h.2.2
  · exact False.elim h
  · exact False.elim h
  · exact congrArg Subtype.val (show F.seed.mate i y = z from h)
  · exact False.elim h
  · exact (D.third_comm x.val (F.c j)).trans
      (congrArg Subtype.val (show F.seed.mate j x = z from h))
  · have he : D.third (F.c k) x.val = y.val :=
      congrArg Subtype.val (show F.seed.mate k x = y from h)
    rw [D.third_comm] at he
    exact (congrArg (D.third x.val) he.symm).trans (D.third_inv _ _)
  · exact False.elim h

theorem necessary [Finite V] (hp : D.Perfect) (hm : 11 ≤ Nat.card V) :
    F.seed.Hamilton ∧ F.seed.TriangleFree ∧ F.seed.TwinFree :=
  (F.seed.noShort_iff (by rw [F.size]; omega)).mp
    (F.seed.noShort_of_perfect D hp F.size F.label F.realizes)

end Frame
end Seed
