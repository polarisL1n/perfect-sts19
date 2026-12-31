import Counted.Segments

/-!
# Transport along the original traversal

The guarded reader is used only to establish the pivot convention.
When it succeeds it returns the original trace, including every site
in order. The second conclusion transports any legal relabelling along
the same branches, without making any assumptions on the packed board.
-/

namespace Counted
open Pricing.Code
open Sts19 (Decoder)

def MapsTo (L : Label → Nat) (c : Nat) (x y : Walk) (g : Nat → Nat) :=
  x.rem ≠ 0 → x = y ∧ Segment L x c g

variable {D : Decoder} {L : Label → Nat}

def visit (f : Nat → Nat → Nat → Walk) (t m i j k c : Nat) :=
  bif c &&& 1 == 0 then
    down (f (t ||| Sts19.link i j k) (m ||| Sts19.mark i j k) (c >>> 1))
  else bif Sts19.block t i j k ((c >>> 1) &&& 63) then rej t i j k (c >>> 7)
    else done 0

def action (D : Decoder) (g : Nat → Nat → Nat → Nat) (t m i j k z : Nat) :=
  bif D.descend z then
    g (t ||| Sts19.link i j k) (m ||| Sts19.mark i j k) (D.afterDescend z)
  else bif Sts19.block t i j k (D.witness z) then D.afterWitness z else 0

variable {f u : Nat → Nat → Nat → Walk} {g : Nat → Nat → Nat → Nat}

theorem visit_maps (spec : Format D L) (prev : ∀ t m c, MapsTo L c (f t m c) (u t m c) (g t m))
    (t m i j k c : Nat) :
    MapsTo L c (visit f t m i j k c) (visit u t m i j k c) (action D g t m i j k) := by
  unfold visit
  simp only [cond_eq_ite]
  split
  · intro h
    obtain ⟨e,p⟩ := prev _ _ _ h
    refine ⟨congrArg down e,?_⟩
    exact Segment.child spec p
      (fun z => bif Sts19.block t i j k (D.witness z) then D.afterWitness z else 0)
  · split
    · exact fun _ => ⟨rfl,Segment.reject spec t i j k c
        (fun z => g (t ||| Sts19.link i j k) (m ||| Sts19.mark i j k) (D.afterDescend z))⟩
    · exact fun h => (h rfl).elim

def follow (x : Walk) (next : Nat → Walk) :=
  bif x.rem == 0 then done 0 else join x (next x.rem)

theorem next_maps {x y : Walk} {c : Nat} {a b : Nat → Nat} {p q : Nat → Walk}
    (h : MapsTo L c x y a) (step : ∀ r, MapsTo L r (p r) (q r) b) :
    MapsTo L c (follow x p) (follow y q) (chain a b) := by
  have good (v : Walk) (k : Nat → Walk) (hp : v.rem ≠ 0) :
      follow v k = join v (k v.rem) := by simp [follow,hp]
  intro ok
  have nz : x.rem ≠ 0 := by
    intro e
    apply ok
    simp [follow,e,done]
  obtain ⟨rfl,hx⟩ := h nz
  rw [good _ _ nz] at ok
  obtain ⟨eq,hy⟩ := step x.rem ok
  rw [good _ _ nz,good _ _ nz]
  exact ⟨congrArg (join x) eq,hx.concat hy⟩

theorem scan_maps (spec : Format D L) (prev : ∀ t m c, MapsTo L c (f t m c) (u t m c) (g t m))
    (t m i j n s c : Nat) :
    MapsTo L c (scan f t m i j n s c) (scan u t m i j n s c)
      (D.scan g t m i j n s) := by
  induction n generalizing s c with
  | zero => exact fun h => (h rfl).elim
  | succ n ih =>
    let k := Sts19.top s
    let s' := s ^^^ (1 <<< k)
    change MapsTo L c
      (bif s == 0 then done c else follow (visit f t m i j k c) (scan f t m i j n s'))
      (bif s == 0 then done c else follow (visit u t m i j k c) (scan u t m i j n s'))
      (fun z => bif s == 0 then z else chain (action D g t m i j k) (D.scan g t m i j n s') z)
    cases e : (s == 0)
    · exact next_maps (visit_maps spec prev _ _ _ _ _ _) (ih s')
    · exact fun _ => ⟨rfl,Segment.empty⟩

theorem transport (spec : Format D L) (n t m c : Nat) :
    MapsTo L c (directed n t m c) (run n t m c) (D.run n t m) := by
  induction n generalizing t m c with
  | zero => exact fun h => (h rfl).elim
  | succ n ih =>
    let i := c &&& 15
    let j := (c >>> 4) &&& 15
    let busy := m.testBit (Sts19.pos (i+1) (j+1))
    let bag := Sts19.cand m (i+1) (j+1)
    change MapsTo L c
      (bif Nat.blt (j+1) (i+1) then bif busy then done 0 else
        node (scan (directed n) t m (i+1) (j+1) 16 bag (c >>> 8)) else done 0)
      (bif busy then done 0 else
        node (scan (run n) t m (i+1) (j+1) 16 bag (c >>> 8))) _
    cases a : Nat.blt (j+1) (i+1)
    · exact fun h => (h rfl).elim
    cases h : busy
    · intro ok
      obtain ⟨e,p⟩ := scan_maps spec ih t m (i+1) (j+1) 16 bag (c >>> 8) ok
      have hi : i < 16 := Nat.and_lt_two_pow (n := 4) c (by decide : 15 < 2^4)
      have hj : j < i := Nat.succ_lt_succ_iff.mp (Nat.blt_eq.mp a)
      refine ⟨congrArg node e,Segment.pivot spec hi hj p ?_⟩
      intro z h1 h2
      rw [Sts19.Decoder.run_succ]
      simp only [h1,h2]
      change (bif busy then 0 else D.scan _ _ _ _ _ _ _ _) = _
      rw [h]
      rfl
    · exact fun p => (p rfl).elim

end Counted
