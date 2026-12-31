import Sharp.Admissible
import Sharp.Paths

/-!
# Projecting two-step tests across a star product

For a fixed uncovered pair, use a permitted third vertex as the vertex
removed from the first factor. Every member of the second factor then
lifts this permitted choice. All old third points keep their status.
-/

open Sum

namespace Seed.Triple.Star

variable {X Y : Type*} {S : Triple X} {T : Triple Y}
  {p : X} {q : Y} {x y : Rest p} {z : Join p q}

theorem project_inj {w : Join p q}
    (hn : project p q z ≠ p) (h : project p q z = project p q w) : z = w := by
  cases z with
  | inl z =>
    cases w with
    | inl w => exact congrArg inl (Subtype.ext h)
    | inr w => exact (hn h).elim
  | inr z => exact (hn rfl).elim

theorem apart_proj (T : Triple Y) (q : Y) (hx : S.Apart x.val p) (z : Join p q) :
    (splice S T p q).Apart (inl x) z ↔ S.Apart x.val (project p q z) := by
  constructor
  · intro h
    constructor
    · exact fun e => h.1 (project_inj (z := inl x) (q := q) x.property e)
    intro i e
    have a := step_project S T p q i x
    exact h.2 i (project_inj (fun u => hx.2 i (a.symm.trans u)) (a.trans e))
  · intro h
    constructor
    · exact fun e => h.1 (congrArg (project p q) e)
    intro i e
    exact h.2 i ((step_project S T p q i x).symm.trans (congrArg (project p q) e))

theorem project_two (T : Triple Y) (q : Y) (hx : S.Apart x.val p) (i j : Colour) :
    project p q (step S T p q i (step S T p q j (inl x))) =
      S.mate i (S.mate j x.val) := by
  rw [step_same S T p q j x (hx.2 j),step_project]

theorem descend (T : Triple Y) (hx : S.Apart x.val p)
    {i j : Colour} (e : z = step S T p q i (step S T p q j (inl x))) :
    project p q z = S.mate i (S.mate j x.val) :=
  (congrArg (project p q) e).trans (project_two T q hx i j)

theorem lift_two (T : Triple Y) (hx : S.Apart x.val p)
    (hz : project p q z ≠ p) {i j : Colour}
    (e : project p q z = S.mate i (S.mate j x.val)) :
    z = step S T p q i (step S T p q j (inl x)) :=
  project_inj hz (e.trans (project_two T q hx i j).symm)

theorem project_hit (hx : S.Apart x.val p) (hy : S.Apart y.val p)
    (e : (splice S T p q).rejected (inl x) (inl y) z) :
    S.rejected x.val y.val (project p q z) := by
  rcases e with (⟨i,j,k,a,b,c,d,f⟩|⟨i,j,k,a,b,c,d,f⟩|⟨i,j,k,a,b,c,d,f⟩)
  · exact .inl ⟨i,j,k,a,b,c,descend T hx d,descend T hx f⟩
  · exact .inr (.inl ⟨i,j,k,a,b,c,descend T hy d,descend T hy f⟩)
  · exact .inr (.inr ⟨i,j,k,a,b,c,descend T hx d,descend T hy f⟩)

theorem lift_hit (T : Triple Y) (hx : S.Apart x.val p) (hy : S.Apart y.val p)
    (hz : project p q z ≠ p) (e : S.rejected x.val y.val (project p q z)) :
    (splice S T p q).rejected (inl x) (inl y) z := by
  rcases e with (⟨i,j,k,a,b,c,d,f⟩|⟨i,j,k,a,b,c,d,f⟩|⟨i,j,k,a,b,c,d,f⟩)
  · exact .inl ⟨i,j,k,a,b,c,lift_two T hx (z := inl y) (q := q) y.property d,
      lift_two T hx hz f⟩
  · exact .inr (.inl ⟨i,j,k,a,b,c,lift_two T hy (z := inl x) (q := q) x.property d,
      lift_two T hy hz f⟩)
  · exact .inr (.inr ⟨i,j,k,a,b,c,lift_two T hx hz d,lift_two T hy hz f⟩)

theorem domain_preimage (q : Y) (hx : 8 ≤ Nat.card X) (hy : 8 ≤ Nat.card Y)
    (a : S.NoShort) (b : T.NoShort) (xy : S.Apart x.val y.val)
    (good : p ∈ S.domain x.val y.val) :
    (splice S T p q).domain (inl x) (inl y) = project p q ⁻¹' S.domain x.val y.val := by
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by omega)
  have := Nat.finite_of_card_ne_zero (show Nat.card Y ≠ 0 by omega)
  have h := size p q
  have ax : S.Apart x.val p := good.1.1
  have ay : S.Apart y.val p := good.1.2
  have ax' := (apart_proj T q ax (inl y)).mpr xy
  ext z
  rw [domain_paths (by omega) (admissible p q hx hy a b) ax',Set.mem_preimage,
    apart_proj T q ax,apart_proj T q ay]
  constructor
  · rintro ⟨az,bz,no⟩
    by_cases e : project p q z = p
    · exact e.symm ▸ good
    exact (domain_paths hx a xy).mpr ⟨az,bz,fun u => no (lift_hit T ax ay e u)⟩
  · intro old
    obtain ⟨az,bz,no⟩ := (domain_paths hx a xy).mp old
    exact ⟨az,bz,fun u => no (project_hit ax ay u)⟩

end Seed.Triple.Star
