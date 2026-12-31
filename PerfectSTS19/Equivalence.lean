import PerfectSTS19.Encoding
import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven.Label

/-!
# Both directions of the interface

Space need not constrain diagonal values. Decoding resets the diagonal to
the identity. Encoding uses an arbitrary injection and arbitrary padding.
The only search modules in the transitive imports define the rules and the
normalisation. No certificate is available here.
-/

open Sts19
open scoped Classical

universe u

namespace Sts19.Space

variable (D : Space)

/-- View the stored points as a genuine type. -/
def inclusion : D.V ↪ P := ⟨Subtype.val,Subtype.val_injective⟩

theorem carrier_spec : SteinerTripleSystem.Carrier D.inclusion D.V :=
  fun q => ⟨fun h => ⟨⟨q,h⟩,rfl⟩,by rintro ⟨w,rfl⟩; exact w.property⟩

theorem order : Nat.card D.V = 19 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,D.size]

/-- Idempotent completion, with no assumption on the old diagonal. -/
def offDiag (a b : D.V) : D.V :=
  if h : a.val ≠ b.val then ⟨D.f a.val b.val,(D.pair a.property b.property h).1⟩ else a

@[simp] theorem offDiag_self (a : D.V) : D.offDiag a a = a := by simp [offDiag]

theorem offDiag_val {a b : D.V} (h : a ≠ b) :
    (D.offDiag a b).val = D.f a.val b.val := by
  have hn : a.val ≠ b.val := fun he => h (Subtype.ext he)
  simp only [offDiag, dite_eq_left hn]

def operation : SteinerOperation D.V where
  op := D.offDiag
  idem := D.offDiag_self
  comm := by
    intro a b
    by_cases h : a = b
    · rw [h]
    apply Subtype.ext
    rw [D.offDiag_val h,D.offDiag_val (Ne.symm h)]
    exact D.comm a.property b.property (fun he => h (Subtype.ext he))
  inv := by
    intro a b
    by_cases h : a = b
    · subst b; simp
    have hn : a.val ≠ b.val := fun he => h (Subtype.ext he)
    have hp := D.pair a.property b.property hn
    have he : a ≠ D.offDiag a b := by
      intro he
      apply hp.2.1
      exact (D.offDiag_val h).symm.trans (congrArg Subtype.val he.symm)
    apply Subtype.ext
    rw [D.offDiag_val he,D.offDiag_val h]
    exact hp.2.2.2

noncomputable def decode : SteinerTripleSystem D.V := D.operation.system

theorem decode_agrees : D.decode.Agrees D.inclusion D.f := by
  intro a b h
  change D.f a.val b.val = (D.operation.system.third a b).val
  rw [SteinerOperation.system_third]
  exact (D.offDiag_val h).symm

/-- The internal structure itself, even without Whole, gives exactly the
standard graph condition on its carrier. -/
theorem decode_perfect : D.decode.Perfect :=
  (SteinerTripleSystem.barrier_transport D.order D.carrier_spec D.decode_agrees).mpr D.barrier

/-- Replace the diagonal, leaving every meaningful pair intact. -/
noncomputable def normalized : Space :=
  D.decode.encode D.inclusion (fun a _ => a) D.order D.decode_perfect

theorem normalized_carrier : D.normalized.V = D.V := by
  ext p
  exact (SteinerTripleSystem.carrier_spec D.inclusion p).trans (D.carrier_spec p).symm

theorem normalized_agrees {a b : P} (ha : a ∈ D.V) (hb : b ∈ D.V) (h : a ≠ b) :
    D.normalized.f a b = D.f a b := by
  let x : D.V := ⟨a,ha⟩
  let y : D.V := ⟨b,hb⟩
  have hn : x ≠ y := fun he => h (congrArg Subtype.val he)
  exact (D.decode.encodeFn_apply D.inclusion (fun a _ => a) x y).trans
    (D.decode_agrees x y hn).symm

end Sts19.Space

namespace SteinerTripleSystem

variable {V : Type u} (S : SteinerTripleSystem V) (e : V ↪ P)
  (pad : P → P → P) (h19 : Nat.card V = 19) (hp : S.Perfect)

theorem encode_whole : Whole (S.encode e pad h19 hp) := by
  intro a b ha hb
  obtain ⟨x,rfl⟩ := (carrier_spec e _).mp ha
  obtain ⟨y,rfl⟩ := (carrier_spec e _).mp hb
  exact (carrier_spec e _).mpr ⟨_,(S.encodeFn_apply e pad x y).symm⟩

theorem encode_diagonal (x : V) :
    (S.encode e pad h19 hp).f (e x) (e x) = e x :=
  (S.encodeFn_apply e pad x x).trans (congrArg e (S.third_self x))

/-- The choice of arbitrary labels away from the carrier cannot affect an entry on it. -/
theorem pad_independent (p q : P → P → P) {a b : P}
    (ha : a ∈ carrier e) (hb : b ∈ carrier e) :
    S.encodeFn e p a b = S.encodeFn e q a b := by
  obtain ⟨x,rfl⟩ := (carrier_spec e _).mp ha
  obtain ⟨y,rfl⟩ := (carrier_spec e _).mp hb
  rw [encodeFn_apply,encodeFn_apply]

/-- Round trip at the level of operations, up to the chosen naming of points. -/
theorem encode_decode :
    ∃ φ : V ≃ (S.encode e pad h19 hp).V, ∀ x y,
      (S.encode e pad h19 hp).decode.third (φ x) (φ y) = φ (S.third x y) := by
  let D := S.encode e pad h19 hp
  let j : V → D.V := fun x => ⟨e x,(carrier_spec e _).mpr ⟨x,rfl⟩⟩
  have hj : Function.Bijective j := by
    refine ⟨fun _ _ he => e.injective (congrArg Subtype.val he),?_⟩
    intro a
    obtain ⟨x,hx⟩ := (carrier_spec e _).mp a.property
    exact ⟨x,Subtype.ext hx⟩
  refine ⟨Equiv.ofBijective j hj, ?_⟩
  intro x y
  change D.decode.third (j x) (j y) = j (S.third x y)
  by_cases he : x = y
  · subst y; simp
  apply Subtype.ext
  exact (D.decode_agrees _ _ (hj.1.ne he)).symm.trans (S.encodeFn_apply e pad x y)

/-- A fixed original block system is perfect iff some stored, total table
realises its values. The reverse direction does not need totality. -/
theorem perfect_iff_representable (h : Nat.card V = 19) :
    S.Perfect ↔ ∃ (D : Space) (j : V ↪ P), Carrier j D.V ∧ S.Agrees j D.f ∧ Whole D := by
  constructor
  · intro hS
    let j := storage h
    let p : P → P → P := fun a _ => a
    exact ⟨S.encode j p h hS, j, carrier_spec j, S.encode_agrees j p, S.encode_whole j p h hS⟩
  · rintro ⟨D,j,ha,ht,_⟩
    exact (barrier_transport h ha ht).mpr D.barrier

theorem perfect_canonical (h : Nat.card V = 19) (hS : S.Perfect) :
    ∃ G : Table, Canon G := by
  obtain ⟨D,_,_,_,hD⟩ := (S.perfect_iff_representable h).mp hS
  exact Frame.exists_canon D hD

end SteinerTripleSystem

namespace Sts19.Space

theorem normalized_whole (D : Space) : Whole D.normalized :=
  D.decode.encode_whole D.inclusion (fun a _ => a) D.order D.decode_perfect

end Sts19.Space
