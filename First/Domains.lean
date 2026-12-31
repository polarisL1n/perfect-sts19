import First.Formula

/-!
# The possible third points at an uncovered pair

Initially a third point has to avoid both closed neighbourhoods. Failures
are split according as the witness lies at either end or at the new point.
-/

open scoped Classical

universe u

namespace Seed

theorem count_by_relation {A B : Type*} [Finite B] {s : Set A} {t : Set B}
    (R : A → B → Prop) (right : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (uniq : ∀ a ∈ s, ∀ c ∈ s, ∀ b, R a b → R c b → a = c) :
    s.ncard ≤ t.ncard := by
  have pick : ∀ a : s, ∃ b : t, R a b := by
    intro a
    obtain ⟨b,h,g⟩ := right a a.property
    exact ⟨⟨b,h⟩,g⟩
  let f : s → t := fun a => Classical.choose (pick a)
  have hf : ∀ a : s, R a (f a) := fun a => Classical.choose_spec (pick a)
  have inj : Function.Injective f := by
    intro a c e
    exact Subtype.ext (uniq _ a.property _ c.property _ (hf a) (e.symm ▸ hf c))
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f inj

namespace Triple

variable {X : Type u} {S : Triple X} {x y z w : X} {i j k : Colour}

def shared (S : Triple X) (x y : X) := S.neighbours x ∩ S.neighbours y

def available (S : Triple X) (x y : X) := S.choices x ∩ S.choices y

def domain (S : Triple X) (x y : X) :=
  {z | z ∈ S.available x y ∧ S.Extend {x,y,z}}

def atEnd (S : Triple X) (x y : X) :=
  {z | z ∈ S.available x y ∧ ∃ i, S.Flag {x,y,z} x i}

def atNew (S : Triple X) (x y : X) :=
  {z | z ∈ S.available x y ∧ ∃ i, S.Flag {x,y,z} z i}

def newColours (S : Triple X) (x y : X) :=
  {i | ∃ z ∈ S.available x y, S.Flag {x,y,z} z i}

theorem shared_symm (S : Triple X) (x y : X) : S.shared x y = S.shared y x :=
  Set.inter_comm _ _

theorem available_symm (S : Triple X) (x y : X) : S.available x y = S.available y x :=
  Set.inter_comm _ _

theorem domain_symm (S : Triple X) (x y : X) : S.domain x y = S.domain y x := by
  ext z
  simp only [domain,Set.mem_ofPred_eq,available_symm S x y,Set.insert_comm x y]

theorem shared_le_two (ht : S.TwinFree) (ne : x ≠ y) : (S.shared x y).ncard ≤ 2 := by
  have f : (S.neighbours x).Finite := Set.finite_range _
  have g : (S.neighbours y).Finite := Set.finite_range _
  by_contra! h
  have ex : S.shared x y = S.neighbours x :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by rw [neighbours_card]; omega) f
  have ey : S.shared x y = S.neighbours y :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by rw [neighbours_card]; omega) g
  exact ne (ht (ex.symm.trans ey))

theorem available_count [Finite X] (hm : 8 ≤ Nat.card X) (h : S.Apart x y) :
    (S.available x y).ncard = Nat.card X - 8 + (S.shared x y).ncard := by
  let P (u : X) := insert u (S.neighbours u)
  have card (u : X) : (P u).ncard = 4 := by
    have hu : u ∉ S.neighbours u := by rintro ⟨i,he⟩; exact S.ne i _ he
    unfold P
    rw [Set.ncard_insert_of_notMem hu,neighbours_card]
  have inter : P x ∩ P y = S.shared x y := by
    ext v
    refine ⟨fun p => ?_,fun p => ⟨Or.inr p.1,Or.inr p.2⟩⟩
    rcases p with ⟨rfl|a,rfl|b⟩
    · exact (h.1 rfl).elim
    · obtain ⟨i,e⟩ := b
      exact (h.symm.2 i e).elim
    · obtain ⟨i,e⟩ := a
      exact (h.2 i e).elim
    · exact ⟨a,b⟩
  have e := Set.ncard_union_add_ncard_inter (P x) (P y)
  rw [inter,card,card] at e
  have d : S.available x y = (P x ∪ P y)ᶜ := by
    rw [available,choices_eq,choices_eq,Set.compl_union]
  rw [d,Set.ncard_compl]
  omega

theorem end_bound [Finite X] (h : S.Apart x y) :
    (S.atEnd x y).ncard ≤ (S.shared x y).ncard := by
  apply count_by_relation (fun z v => ∃ i, S.Flag {x,y,z} x i ∧ S.mate i y = v)
  · rintro z ⟨_,i,hi⟩
    obtain ⟨j,_,e⟩ := hi.path (y:=y) (by simp) h.1
    exact ⟨_,⟨⟨j,e.symm⟩,⟨i,rfl⟩⟩,i,hi,rfl⟩
  · rintro z ⟨⟨hz,gz⟩,_⟩ w _ v ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    have q : j = i := S.distinct_at y e
    subst j
    have r : z ∈ ({x,y,w} : Set X) := by rw [← hi.unique_set hj]; simp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at r
    exact (r.resolve_left hz.1.symm).resolve_left gz.1.symm

theorem failed_equals (hm : 8 ≤ Nat.card X) (seed : S.NoShort) (h : S.Apart x y) :
    S.available x y \ S.domain x y = S.atEnd x y ∪ S.atEnd y x ∪ S.atNew x y := by
  ext z
  constructor
  · rintro ⟨hv,hd⟩
    have c : ({x,y,z} : Set X).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨x,y,z,h.1,hv.1.1,hv.2.1,rfl⟩
    have g := extend_iff hm seed c (free_of_apart h hv.1 hv.2)
    have neg : ¬ S.Extend {x,y,z} := fun e => hd ⟨hv,e⟩
    rw [g] at neg
    push Not at neg
    obtain ⟨v,i,f⟩ := neg
    have mem := f.member
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl (.inl ⟨hv,i,f⟩)
    · exact .inl (.inr ⟨⟨hv.2,hv.1⟩,i,by rw [Set.insert_comm]; exact f⟩)
    · exact .inr ⟨hv,i,f⟩
  · intro p
    have help : ∀ v i, z ∈ S.available x y → S.Flag {x,y,z} v i →
        z ∈ S.available x y \ S.domain x y := by
      intro v i ha hf
      have c : ({x,y,z} : Set X).ncard = 3 :=
        Set.ncard_eq_three.mpr ⟨x,y,z,h.1,ha.1.1,ha.2.1,rfl⟩
      exact ⟨ha,fun d => (extend_iff hm seed c (free_of_apart h ha.1 ha.2)).mp d.2 _ _ hf⟩
    rcases p with ((⟨a,i,f⟩|⟨a,i,f⟩)|⟨a,i,f⟩)
    · exact help _ _ a f
    · rw [Set.insert_comm] at f
      exact help _ _ ⟨a.2,a.1⟩ f
    · exact help _ _ a f

end Triple
end Seed
