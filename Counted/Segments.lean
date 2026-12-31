import Counted.Formats
import Counted.Order

/-!
# Concatenation of accepted stream segments

A segment transports *every* valid list of witnesses to a word
leaving any prescribed positive suffix unread. A zero suffix is
reserved for failure. The two exact shift equations track the old
and the new length without a machine word bound.
-/

namespace Counted
open Pricing.Code
open Sts19 (Decoder)

def legal (w : Label) (s : Site) : Prop :=
  Sts19.block s.board s.i s.j s.k w.val = true

def old (x : Walk) := 8*x.pivots + x.descents + 7*(x.sites []).length

def cost (L : Label → Nat) (x : Walk) (ws : List Label) :=
  7*x.pivots + 2*x.descents + (ws.map L).sum

structure Segment (L : Label → Nat) (x : Walk) (c : Nat) (f : Nat → Nat) : Prop where
  append : ∀ tail, x.sites tail = x.sites [] ++ tail
  before : c >>> old x = x.rem
  after : ∀ ws, List.Forall₂ legal ws (x.sites []) → ∀ s : Nat, s ≠ 0 →
    ∃ z : Nat, z >>> cost L x ws = s ∧ f z = s

variable {D : Decoder} {L : Label → Nat} {x y : Walk} {c : Nat} {f g : Nat → Nat}

theorem Segment.empty : Segment L (done c) c id := by
  refine ⟨fun _ => rfl,by simp [old,done],?_⟩
  intro ws ok s _
  change List.Forall₂ legal ws [] at ok
  cases ok
  exact ⟨s,by simp [cost,done],rfl⟩

def chain (f g : Nat → Nat) (z : Nat) :=
  bif f z == 0 then 0 else g (f z)

theorem Segment.concat (a : Segment L x c f) (b : Segment L y x.rem g) :
    Segment L (join x y) c (chain f g) := by
  have sites : (join x y).sites [] = x.sites [] ++ y.sites [] := a.append _
  refine ⟨?_,?_,?_⟩
  · intro t
    rw [sites]
    change x.sites (y.sites t) = _
    rw [a.append,b.append,List.append_assoc]
  · have amount : old (join x y) = old x + old y := by
      simp only [old,sites,List.length_append]
      change 8*(x.pivots + y.pivots) + (x.descents + y.descents) + _ = _
      omega
    rw [amount,Nat.shiftRight_add,a.before,b.before]
    rfl
  · intro ws ok s hs
    rw [sites] at ok
    let n := (x.sites []).length
    have l := List.forall₂_take_append _ _ _ ok
    have r := List.forall₂_drop_append _ _ _ ok
    obtain ⟨u,hu,eu⟩ := b.after _ r s hs
    have nz : u ≠ 0 := by
      have h := Nat.shiftRight_le u (cost L y (ws.drop n))
      exact fun e => hs (hu.symm.trans (Nat.eq_zero_of_le_zero (e ▸ h)))
    obtain ⟨v,hv,ev⟩ := a.after _ l u nz
    have amount : cost L (join x y) ws =
        cost L x (ws.take n) + cost L y (ws.drop n) := by
      have h : (ws.map L).sum = ((ws.take n).map L).sum + ((ws.drop n).map L).sum := by
        rw [← List.sum_append,← List.map_append,List.take_append_drop]
      unfold cost
      change 7*(x.pivots + y.pivots) + 2*(x.descents + y.descents) + _ = _
      omega
    refine ⟨v,?_,?_⟩
    · rw [amount,Nat.shiftRight_add,hv,hu]
    · simp [chain,ev,nz,eu]

theorem Segment.reject (spec : Format D L) (t i j k c : Nat) (fallback : Nat → Nat) :
    Segment L (rej t i j k (c >>> 7)) c
      (fun z => bif D.descend z then fallback z else
        bif Sts19.block t i j k (D.witness z) then D.afterWitness z else 0) := by
  refine ⟨fun _ => rfl,rfl,?_⟩
  intro ws ok s _
  change List.Forall₂ legal ws [⟨t,i,j,k⟩] at ok
  cases ok with
  | cons e h =>
    cases h
    rename_i w
    obtain ⟨z,hz,hd,hw,ht⟩ := spec.reject w s
    change Sts19.block t i j k w.val = true at e
    exact ⟨z,by simpa [cost,rej] using hz,by simp [hd,hw,e,ht]⟩

theorem Segment.child (spec : Format D L) (a : Segment L x (c >>> 1) f) (fallback : Nat → Nat) :
    Segment L (down x) c (fun z => bif D.descend z then f (D.afterDescend z) else fallback z) := by
  refine ⟨a.append,?_,?_⟩
  · have amount : old (down x) = 1 + old x := by
      change 8*x.pivots + (x.descents+1) + 7*(x.sites []).length = _
      unfold old
      omega
    rw [amount,Nat.shiftRight_add,a.before]
    rfl
  · intro ws h s hs
    obtain ⟨u,hu,eu⟩ := a.after ws h s hs
    obtain ⟨z,hz,hd,ht⟩ := spec.child u
    have amount : cost L (down x) ws = 2 + cost L x ws := by
      change 7*x.pivots + 2*(x.descents+1) + (ws.map L).sum = _
      unfold cost
      omega
    exact ⟨z,by rw [amount,Nat.shiftRight_add,hz,hu],by simp [hd,ht,eu]⟩

theorem Segment.pivot (spec : Format D L) {i j : Nat} (hi : i < 16) (hj : j < i)
    (a : Segment L x (c >>> 8) f)
    (use : ∀ z, D.pivot z &&& 15 = i → (D.pivot z >>> 4) &&& 15 = j →
      g z = f (D.afterPivot z)) :
    Segment L (node x) c g := by
  refine ⟨a.append,?_,?_⟩
  · have amount : old (node x) = 8 + old x := by
      change 8*(x.pivots+1) + x.descents + 7*(x.sites []).length = _
      unfold old
      omega
    rw [amount,Nat.shiftRight_add,a.before]
    rfl
  · intro ws h s hs
    obtain ⟨u,hu,eu⟩ := a.after ws h s hs
    obtain ⟨z,hz,a1,a2,a3⟩ := spec.pair i j hi hj u
    have amount : cost L (node x) ws = 7 + cost L x ws := by
      change 7*(x.pivots+1) + 2*x.descents + (ws.map L).sum = _
      unfold cost
      omega
    exact ⟨z,by rw [amount,Nat.shiftRight_add,hz,hu],by rw [use z a1 a2,a3,eu]⟩

end Counted
