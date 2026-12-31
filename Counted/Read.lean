import Counted.Scan
import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven.Engine

/-!
# Erasing the instrumentation

At every fuel and on arbitrary, possibly malformed inputs, projection to
the unread suffix gives exactly the upstream interpreter. No assumption
about how an input was generated appears here.
-/

namespace Counted

theorem block_eq (t i j k w : Nat) :
    block t i j k w = Sts19.block t i j k w := rfl

theorem mask_eq (m i j : Nat) : cand m i j = Sts19.cand m i j := rfl

theorem scan_eq (f : Nat → Nat → Nat → Walk) (g : Nat → Nat → Nat → Nat)
    (h : ∀ t m c, (f t m c).rem = g t m c) (t m i j n s c : Nat) :
    (scan f t m i j n s c).rem = Sts19.sweep g t m i j n s c := by
  induction n generalizing s c with
  | zero => rfl
  | succ n ih =>
    change
      (bif s == 0 then done c else
        let k := Sts19.top s
        let r := bif c &&& 1 == 0 then
          down (f (t ||| Sts19.link i j k) (m ||| Sts19.mark i j k) (c >>> 1))
          else bif Sts19.block t i j k ((c >>> 1) &&& 63)
            then rej t i j k (c >>> 7) else done 0
        bif r.rem == 0 then done 0 else
          join r (scan f t m i j n (s ^^^ (1 <<< k)) r.rem)).rem = _
    rw [Sts19.sweep_succ]
    have cnd (p : Bool) (x y : Walk) :
        (bif p then x else y).rem = (bif p then x.rem else y.rem) := by cases p <;> rfl
    simp only [cnd,join,down,rej,done,h,ih]

theorem run_eq (n t m c : Nat) :
    (run n t m c).rem = Sts19.verify n t m c := by
  induction n generalizing t m c with
  | zero => rfl
  | succ n ih =>
    change
      (bif m.testBit (Sts19.pos ((c &&& 15) + 1) (((c >>> 4) &&& 15) + 1))
       then done 0 else
       node (scan (run n) t m ((c &&& 15) + 1) (((c >>> 4) &&& 15) + 1) 16
        (Sts19.cand m ((c &&& 15) + 1) (((c >>> 4) &&& 15) + 1)) (c >>> 8))).rem = _
    rw [Sts19.verify_succ]
    simp only [cond_eq_ite]
    split
    · rfl
    · exact scan_eq (run n) (Sts19.verify n) ih _ _ _ _ _ _ _

def Batch.boundary : Batch → Bool
  | .single a => a.m &&& Sts19.border == Sts19.border
  | .pair a b => a.boundary && b.boundary

def Batch.Every (p : Input → Prop) : Batch → Prop
  | .single a => p a
  | .pair a b => Batch.Every p a ∧ Batch.Every p b

theorem original (b : Batch) (h : b.trace.ok = true) (hb : b.boundary = true) :
    b.Every (fun a => Sts19.replay (a.t,a.m) a.c = true ∧ Sts19.Dead (a.t,a.m)) := by
  induction b with
  | single a =>
    have e : Sts19.replay (a.t,a.m) a.c = true := by
      unfold Sts19.replay
      rw [Bool.and_eq_true]
      refine ⟨hb, ?_⟩
      change Nat.beq (run 34 a.t a.m a.c).rem 1 = true at h
      rw [run_eq] at h
      exact h
    exact ⟨e,Sts19.certified a.c e⟩
  | pair a b l r =>
    simp only [Batch.trace,Batch.boundary,Bool.and_eq_true] at h hb
    exact ⟨l h.1 hb.1,r h.2 hb.2⟩

end Counted
