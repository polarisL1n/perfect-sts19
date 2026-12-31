import PerfectSTS19.Eight
import PerfectSTS19.Unbounded

/-!
# The case alphabet and its unique optimal assignment of lengths

The feasibility of the displayed prefix table is checked on the actual
constants used in the decoder. The incidence data are explicit hypotheses
of optimality. They are not hypotheses of the formal exclusion.
-/

open Finset Pricing.Unbounded

namespace Pricing.Code

abbrev Label := Fin 57

def G : Finset Label := {16,17,18,35,36,37,56}

def H : Finset Label := {16,17,18,35,36,37,54,55,56}

def T : Finset Label := H ∪ (univ.filter fun w => 38 ≤ w.val ∧ w.val < 54)

def width : Label → ℕ := target G H T

def literal (w : Label) : ℕ :=
  match w.val with
  | 16 => 1
  | 17 => 2
  | 18 => 5
  | 35 => 6
  | 36 => 9
  | 37 => 10
  | 56 => 13
  | 54 => 14
  | 55 => 30
  | i => if 38 ≤ i then 3 + 8*(i-38) else 7 + 8*(if i < 16 then i else i-3)

theorem tiers : G ⊆ H ∧ H ⊆ T ∧ G.card = 7 ∧ H.card = 9 ∧ T.card = 25 := by
  decide +kernel

theorem widths : ∀ w, 4 ≤ width w ∧ width w ≤ 8 ∧ literal w < 2^(width w) := by
  decide +kernel

theorem capacity : Capacity width 2 := by
  unfold Capacity
  decide +kernel

/-- The entry of a rejection is unchanged by every possible choice of
following bits. Four bits of continuation suffice for an eight-bit lookup
because the shortest rejection occupies four bits. -/
theorem recognition : ∀ w : Label, ∀ t : Fin 16,
    let data := literal w + t.val * 2^(width w)
    Sts19.eightDecoder.descend data = false ∧
    Nat.land (Sts19.Eight.entry data) 1023 = w.val + 64*width w := by
  decide +kernel

/-- A descent has low bits 00 for every possible continuation. -/
theorem descent : ∀ t : Fin 64,
    Sts19.eightDecoder.descend (4*t.val) = true ∧
    Sts19.eightDecoder.afterDescend (4*t.val) = t.val := by
  decide +kernel

/-- Prefix freedom in low-bit-first order. Descent is the two-bit word 00.
A rejection has length at least two and a nonzero low pair, so neither
type of word can be a prefix of the other. -/
def Prefix (n c : Label → ℕ) : Prop :=
  (∀ w, 2 ≤ n w ∧ c w < 2^(n w) ∧ c w % 4 ≠ 0) ∧
  (∀ i j, n i ≤ n j → c j % 2^(n i) = c i → i = j)

set_option maxHeartbeats 2200000 in
theorem prefixFree : Prefix width literal := by
  unfold Prefix
  decide +kernel

/-- Swapping two short labels realizes the second distinct assignment. -/
def nextG : Finset Label := {16,17,18,35,36,37,55}
def nextWidth : Label → ℕ := target nextG H T
def exchange (w : Label) : Label := if w = 55 then 56 else if w = 56 then 55 else w

theorem alternative : Prefix nextWidth (literal ∘ exchange) ∧
    nextWidth ≠ width ∧ nextG ⊆ H ∧ Capacity nextWidth 2 := by
  have twice : ∀ w, exchange (exchange w) = w := by decide +kernel
  have eq : nextWidth = width ∘ exchange := by
    funext w
    exact (by decide +kernel : ∀ x, nextWidth x = (width ∘ exchange) x) w
  refine ⟨?_, ?_, by decide +kernel, ?_⟩
  · rw [eq]
    refine ⟨fun w => prefixFree.1 (exchange w), ?_⟩
    intro i j h e
    have he := prefixFree.2 (exchange i) (exchange j) h e
    exact (twice i).symm.trans ((congrArg exchange he).trans (twice j))
  · intro h
    exact (by decide +kernel : nextWidth 55 ≠ width 55) (congrFun h 55)
  · unfold Capacity
    decide +kernel

universe v
variable {R : Type v} [DecidableEq R] [Fintype R]

/-- Observable data about the incidence relation on a fixed forest. -/
structure Counts (A : Label → Finset R) : Prop where
  sites : Fintype.card R = 2037386
  valid : ∀ r, ∃ w, r ∈ A w
  price₁ : Separated A H ∅ 230400 0
  price₄ : Separated A H G 115200 384728
  price₅ : Separated A H H 57600 896840
  price₆ : Separated A H H 28800 1156040
  large : (G.biUnion A).card = 1191128
  middle : (H.biUnion A).card = 1415240
  short : (T.biUnion A).card = 1724682
  floor : ∀ w ∈ T, 15209 ≤ (forced A w).card
  ceiling : ∀ w ∉ T, (A w \ T.biUnion A).card ≤ 13069
  single : ∀ w, 3700 ≤ (forced A w).card
  deficit : (∑ w, (7400 - (forced A w).card)) ≤ 681

/-- The price certificate gives an attained optimum and isolates the
unique assigned length of every symbol, without restricting competitors
to a finite maximum length. -/
theorem optimum (A : Label → Finset R) (data : Counts A) :
    Capacity width 2 ∧
    (∃ f : R → Label, (∀ r, r ∈ A (f r)) ∧ bits width 2 f = 17370718) ∧
    ∀ (L : Label → ℕ) (b : ℕ), (∀ w, 0 < L w) → 0 < b → Capacity L b →
      ∀ f : R → Label, (∀ r, r ∈ A (f r)) →
        17370718 ≤ bits L b f ∧ (bits L b f < 17371059 → b = 2 ∧ L = width) := by
  obtain ⟨gh,ht,hg,hh,nt⟩ := tiers
  refine ⟨capacity, attain A G H T 0 data.sites gh ht data.large data.middle data.short data.valid, ?_⟩
  exact Unbounded.lower_bound A G H T (by simp [Label]) data.sites hg hh nt data.price₁
    data.price₄ data.price₅ data.price₆ data.short data.floor data.ceiling
    data.single data.deficit

/-- With the coverage of the swapped set, the 341-bit gap is sharp. -/
theorem runner_up (A : Label → Finset R) (data : Counts A)
    (other : (nextG.biUnion A).card = 1190787) :
    Prefix nextWidth (literal ∘ exchange) ∧ nextWidth ≠ width ∧
    (∃ f : R → Label, (∀ r, r ∈ A (f r)) ∧ bits nextWidth 2 f = 17371059) ∧
    ∀ (L : Label → ℕ) (b : ℕ), (∀ w, 0 < L w) → 0 < b → Capacity L b →
      (b ≠ 2 ∨ L ≠ width) → ∀ f : R → Label, (∀ r, r ∈ A (f r)) →
        17371059 ≤ bits L b f := by
  refine ⟨alternative.1, alternative.2.1, ?_, ?_⟩
  · exact attain A nextG H T 341 data.sites alternative.2.2.1 tiers.2.1
      (by omega) data.middle data.short data.valid
  · intro L b hl hb hc different f ok
    by_contra! cheaper
    obtain ⟨rfl, rfl⟩ := ((optimum A data).2.2 L b hl hb hc f ok).2 cheaper
    simp at different

end Pricing.Code
