import First.Polygons
import First.Counting

/-!
# Counting the exclusions

Orient a pentagon by choosing the endpoint of the unique colour at which
to start. Give a hexagon a starting point and a traversal direction. The
counts in the formula use these rooted, directed conventions.
-/

open scoped Classical

universe u

namespace Seed.Triple

variable {X : Type u} {S : Triple X} {T : Set X}
  {x y z : X} {i j k l : Colour}

def useful (S : Triple X) : Set (X × Colour) := {p | S.Free (S.candidate p)}

def failures (S : Triple X) : Set (Set X) :=
  {T | T.ncard = 3 ∧ S.Free T ∧ ¬ S.Extend T}

def witnesses (S : Triple X) (T : Set X) : Set (X × Colour) :=
  {p | S.Flag T p.1 p.2}

theorem witness_inj (hm : 8 ≤ Nat.card X) (hh : S.Hamilton) (T : Set X) :
    Set.InjOn Prod.fst (S.witnesses T) := by
  rintro ⟨x,i⟩ h ⟨y,j⟩ g e
  change x = y at e
  subst y
  exact Prod.ext rfl (Flag.unique_colour hm hh h g)

theorem witness_full (ht : S.TwinFree) (f : S.Flag T x i) (g : S.Flag T y l)
    (ne : x ≠ y) : Prod.fst '' S.witnesses T = T := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨v,d⟩,h,rfl⟩
    exact Flag.member h
  · obtain ⟨j,k,hij,hik,hjk,rfl,rfl⟩ := f.orient g.member ne
    obtain ⟨_,hex⟩ := identify_other ht hij hik hjk g
    have third := (second_flag hik hij hjk.symm).mpr hex.swap
    rw [S.proposal_swap x i k j] at third
    intro t h
    simp only [proposal,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨(_,i),f,rfl⟩
    · exact ⟨(_,l),g,rfl⟩
    · exact ⟨(_,k),third,rfl⟩

theorem one_or_three (hm : 8 ≤ Nat.card X) (h : S.NoShort)
    (bad : T ∈ S.failures) :
    (S.witnesses T).ncard = 1 ∨ (S.witnesses T).ncard = 3 := by
  obtain ⟨n,fr,fail⟩ := bad
  rw [extend_iff hm h n fr] at fail
  push Not at fail
  obtain ⟨x,i,f⟩ := fail
  have hh := ((S.noShort_iff hm).mp h).1
  have ht := twin_free hm h
  have inj := witness_inj hm hh T
  by_cases all : ∀ p ∈ S.witnesses T, p = (x,i)
  · left
    apply Set.ncard_eq_one.mpr
    refine ⟨(x,i),Set.Subset.antisymm (fun p hp => all p hp) ?_⟩
    exact Set.singleton_subset_iff.mpr f
  push Not at all
  obtain ⟨⟨y,l⟩,g,ne⟩ := all
  right
  have d : x ≠ y := fun e => ne (inj g (show (x,i) ∈ S.witnesses T from f) e.symm)
  rw [← inj.ncard_image,witness_full ht f g d,n]

theorem maps_failure (hm : 8 ≤ Nat.card X) (h : S.NoShort) (p : X × Colour)
    (hp : p ∈ S.useful) : S.candidate p ∈ S.failures := by
  have ht := S.candidate_size p
  exact ⟨ht,hp,fun g => (extend_iff hm h ht hp).mp g p.1 p.2 (S.candidate_flag _ _)⟩

theorem fibre_failure (bad : T ∈ S.failures) :
    {p | p ∈ S.useful ∧ S.candidate p = T} = S.witnesses T := by
  ext ⟨x,i⟩
  constructor
  · rintro ⟨_,rfl⟩
    exact S.candidate_flag _ _
  · intro hf
    have e := (show S.Flag T x i from hf).candidate
    exact ⟨show S.Free (S.candidate (x,i)) from e ▸ bad.2.1,e.symm⟩

theorem pentagon_count (ht : S.TriangleFree) :
    S.Pentagons.ncard = S.usefulᶜ.ncard := by
  apply Set.ncard_congr (fun p _ => (p.1,p.2.1))
  · rintro ⟨x,i,j,k⟩ ⟨hij,hik,hjk,hp⟩
    change ¬ S.Free (S.candidate (x,i))
    rw [S.candidate_eq x hij hik hjk]
    exact hp.excluded
  · rintro ⟨x,i,j,k⟩ ⟨y,l,a,b⟩ ⟨hij,hik,hjk,hp⟩ ⟨hla,hlb,hab,hq⟩ e
    change (x,i) = (y,l) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rcases three i j k hij hik hjk a with E|E|E <;>
      rcases three i j k hij hik hjk b with G|G|G <;>
      subst a <;> subst b <;> first | contradiction | rfl | exact (hp.no_swap hjk hq).elim
  · rintro ⟨x,i⟩ hn
    obtain ⟨a,b,c⟩ := colours i
    rcases pent_of_excluded (x:=x) ht a b c hn with p|p
    · exact ⟨(x,i,_,_),⟨a,b,c,p⟩,rfl⟩
    · exact ⟨(x,i,_,_),⟨b,a,c.symm,p⟩,rfl⟩

def collisions (S : Triple X) : Set ((X × Colour) × (X × Colour)) :=
  {p | p.1 ∈ S.useful ∧ p.2 ∈ S.useful ∧ p.1 ≠ p.2 ∧
       S.candidate p.1 = S.candidate p.2}

theorem hexagon_count (hm : 8 ≤ Nat.card X) (h : S.NoShort) :
    S.Hexagons.ncard = S.collisions.ncard := by
  obtain ⟨hh,hf,ht⟩ := (S.noShort_iff hm).mp h
  let map : Key X → (X × Colour) × (X × Colour) :=
    fun (x,i,j,_) => ((x,i),(S.mate i (S.mate j x),j))
  apply Set.ncard_congr (fun p _ => map p)
  · rintro ⟨x,i,j,k⟩ ⟨hij,hik,hjk,hex⟩
    have ex : S.candidate (x,i) = _ := S.candidate_eq x hij hik hjk
    have ey := ((second_flag hij hik hjk).mpr hex).candidate
    have a : S.Free (S.candidate (x,i)) := by rw [ex]; exact hex.free hf hij hik hjk
    have e := ex.trans ey
    refine ⟨a,?_,fun E => hij (congrArg Prod.snd E),e⟩
    change S.Free (S.candidate (_,j))
    exact e ▸ a
  · rintro ⟨x,i,j,k⟩ ⟨y,l,a,b⟩ ⟨hij,hik,hjk,_⟩ ⟨hla,hlb,hab,_⟩ e
    have d₁ : (x,i) = (y,l) := congrArg Prod.fst e
    have d₂ : j = a := congrArg (fun p => p.2.2) e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj d₁
    subst a
    rcases three i j k hij hik hjk b with E|E|E <;> subst b <;> first | contradiction | rfl
  · rintro ⟨⟨x,i⟩,⟨y,l⟩⟩ ⟨_,_,ne,e⟩
    have f := S.candidate_flag x i
    have g : S.Flag (S.candidate (x,i)) y l := by rw [e]; exact S.candidate_flag y l
    have n : x ≠ y := fun E => ne (witness_inj hm hh _ (show (x,i) ∈ S.witnesses _ from f)
        (show (y,l) ∈ S.witnesses _ from g) E)
    obtain ⟨j,k,hij,hik,hjk,rfl,d⟩ := f.orient g.member n
    rw [d] at g
    obtain ⟨rfl,hex⟩ := identify_other ht hij hik hjk g
    exact ⟨(x,i,_,_),⟨hij,hik,hjk,hex⟩,rfl⟩

theorem failure_count [Finite X] (hm : 8 ≤ Nat.card X) (h : S.NoShort) :
    S.Hexagons.ncard + 3*S.failures.ncard + 3*S.Pentagons.ncard = 9*Nat.card X := by
  have e : S.collisions.ncard + 3*S.failures.ncard = 3*S.useful.ncard := by
    apply by_one_or_three S.candidate (maps_failure hm h)
    intro T ht
    dsimp only
    rw [fibre_failure ht]
    exact one_or_three hm h ht
  have q := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ S.useful)
  rw [Set.ncard_univ,Nat.card_prod,show Nat.card Colour = 3 by simp [Colour]] at q
  rw [hexagon_count hm h, pentagon_count (triangle_free hm h),e]
  have eq : Set.univ \ S.useful = S.usefulᶜ := by ext p; simp
  rw [eq] at q
  omega

end Seed.Triple
