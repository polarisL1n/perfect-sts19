import Init

/-!
# Instrumented reading of the archived proof streams

The packing primitives through `cand` are copied from the pinned Engine.lean
(Apache-2.0, see NOTICE). This file changes the namespace and adds an
instrumented evaluator without Mathlib imports. With three labels fixed
we test every possible orientation and second colour using `block`.
The semantics file identifies these constants with their inherited
counterparts and proves equality of the control flow for all inputs.

The low digit in a sparse mask is label 0. Digits have width 22.
A site contributes one in each of the columns applicable to that site.
Individual checks cover contiguous slices of the occurrence list.
-/

namespace Counted

def pos (a b : Nat) : Nat := Nat.add (Nat.mul 20 a) b

def flag (a b : Nat) : Nat := Nat.shiftLeft 1 (pos a b)

def mark (a b c : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (flag a b) (flag b a))
    (flag a c)) (flag c a)) (flag b c)) (flag c b)

def read (t a b : Nat) : Nat := Nat.land (Nat.shiftRight t (Nat.mul 5 (pos a b))) 31

def entry (a b c : Nat) : Nat := Nat.shiftLeft c (Nat.mul 5 (pos a b))

def link (a b c : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (entry a b c) (entry b a c))
    (entry a c b)) (entry c a b)) (entry b c a)) (entry c b a)

def path (t x d q : Nat) : Nat := read t d (read t x q)

def bad (t x a b d : Nat) : Bool :=
  let u := path t x d (read t d a)
  let v := path t x d u
  !(Nat.beq d x) && !(Nat.beq d a) && !(Nat.beq d b) &&
    (Nat.beq u b || Nat.beq v b || Nat.beq (path t x d v) b)

def block (t i j k w : Nat) : Bool :=
  let d := Nat.add (Nat.mod w 19) 1
  bif Nat.ble w 18 then bad t i j k d else
  bif Nat.ble w 37 then bad t j i k d else bad t k i j d

def rest (s : Nat) : Nat := Nat.land s (Nat.sub s 1)

def top (s : Nat) : Nat :=
  Nat.land (Nat.shiftRight 11533576353709293743022441472
    (Nat.mul 5 (Nat.mod (Nat.sub s (rest s)) 19))) 31

def cand (m i j : Nat) : Nat :=
  Nat.xor 131070 (Nat.land (Nat.lor (Nat.shiftRight m (Nat.mul 20 i))
    (Nat.shiftRight m (Nat.mul 20 j))) 131070)

/-- The distinctive bit of column i in a base-2^22 encoding. -/
def power (i : Nat) := Nat.shiftLeft 1 (Nat.mul 22 i)

def spread (p : Nat → Bool) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i a => bif p i then Nat.add a (power i) else a) n

def sparse (t i j k : Nat) := spread (block t i j k) 57

def unique (x : Nat) := bif Nat.beq (rest x) 0 then x else 0
def onMiss (x mask : Nat) := bif Nat.beq (Nat.land x mask) 0 then x else 0

-- Each literal is identified by a theorem with its mathematical set.
def fmask := 0x400001000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def gmask := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400001000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def nmask := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400001000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def hmask := 0x100000400001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400001000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def jmask := 0x100000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400001000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def tmask := 0x100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def bit (x mask n : Nat) := bif Nat.beq (Nat.land x mask) 0 then 0 else power n

/-- Six blocks of 57 columns followed by seven scalar observations.
The blocks count raw incidence, forced sites, independence within H and
the marginal gains relative to H, T and F, in this order. -/
def packet (x : Nat) : Nat :=
  x + ((unique x) <<< 1254) +
    ((unique (x &&& hmask)) <<< 2508) +
    ((onMiss x hmask) <<< 3762) +
    ((onMiss x tmask) <<< 5016) +
    ((onMiss x fmask) <<< 6270) +
    bit x fmask 342 + bit x nmask 343 + bit x gmask 344 + bit x jmask 345 +
    bit x hmask 346 + bit x tmask 347 + (bif Nat.beq x 0 then 0 else power 348)


structure Site where
  board : Nat
  i : Nat
  j : Nat
  k : Nat

def Site.contribution (s : Site) : Nat := packet (sparse s.board s.i s.j s.k)

def tally (xs : List Site) : Nat :=
  xs.foldr (fun s a => Nat.add s.contribution a) 0

/-- The final field is a difference list of individual rejections.
Keeping the sites separate allows several legal witnesses at a site. -/
structure Walk where
  rem : Nat
  pivots : Nat
  descents : Nat
  sites : List Site → List Site

def done (c : Nat) : Walk := ⟨c,0,0,id⟩

def join (a b : Walk) : Walk :=
 ⟨b.rem,Nat.add a.pivots b.pivots,Nat.add a.descents b.descents,
   fun tail => a.sites (b.sites tail)⟩

def rej (t i j k c : Nat) : Walk :=
 ⟨c,0,0,fun tail => ⟨t,i,j,k⟩ :: tail⟩

def down (r : Walk) : Walk := {r with descents := Nat.add r.descents 1}

def node (r : Walk) : Walk := {r with pivots := Nat.add r.pivots 1}

def scan (child : Nat → Nat → Nat → Walk) (t m i j : Nat) (fuel : Nat) :
    Nat → Nat → Walk :=
  Nat.rec (motive := fun _ => Nat → Nat → Walk) (fun _ _ => done 0)
   (fun _ loop s c =>
      bif Nat.beq s 0 then done c else
      let k := top s
      let r := bif Nat.beq (Nat.land c 1) 0 then
        down (child (Nat.lor t (link i j k)) (Nat.lor m (mark i j k)) (Nat.shiftRight c 1))
        else bif block t i j k (Nat.land (Nat.shiftRight c 1) 63)
          then rej t i j k (Nat.shiftRight c 7) else done 0
      bif Nat.beq r.rem 0 then done 0 else
        join r (loop (Nat.xor s (Nat.shiftLeft 1 k)) r.rem)) fuel

def run (fuel : Nat) : Nat → Nat → Nat → Walk :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Walk) (fun _ _ _ => done 0)
    (fun _ child t m c =>
     let i := Nat.add (Nat.land c 15) 1
     let j := Nat.add (Nat.land (Nat.shiftRight c 4) 15) 1
     bif m.testBit (pos i j) then done 0 else
       node (scan child t m i j 16 (cand m i j) (Nat.shiftRight c 8))) fuel


structure Input where
  t : Nat
  m : Nat
  c : Nat

structure Trace where
  ok : Bool
  pivots : Nat
  descents : Nat
  sites : List Site

def evaluate (a : Input) : Trace :=
  let r := run 34 a.t a.m a.c
  ⟨Nat.beq r.rem 1,r.pivots,r.descents,r.sites []⟩


/-- A binary tree keeps the additions balanced independently of the case order. -/
inductive Batch where
  | single (a : Input)
  | pair (a b : Batch)

def Batch.size : Batch → Nat
  | .single _ => 1
  | .pair a b => a.size + b.size

def Batch.trace : Batch → Trace
  | .single a => evaluate a
  | .pair a b =>
    let x := a.trace
    let y := b.trace
    ⟨x.ok && y.ok,x.pivots + y.pivots,x.descents + y.descents,x.sites ++ y.sites⟩

structure Checked (b : Batch) (r p d n z : Nat) : Prop where
  records : b.size = r
  clean : b.trace.ok = true
  pivots : b.trace.pivots = p
  descents : b.trace.descents = d
  sites : b.trace.sites.length = n
  columns : tally b.trace.sites = z

theorem tally_append (xs ys : List Site) :
    tally (xs ++ ys) = tally xs + tally ys := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih =>
    change a.contribution + tally (xs ++ ys) = a.contribution + tally xs + tally ys
    rw [ih,Nat.add_assoc]

theorem Checked.pair {a b : Batch} {ra pa da na za rb pb db nb zb : Nat}
    (x : Checked a ra pa da na za) (y : Checked b rb pb db nb zb) :
    Checked (.pair a b) (ra + rb) (pa + pb) (da + db) (na + nb) (za + zb) := by
  constructor
  · simp only [Batch.size,x.records,y.records]
  · simp only [Batch.trace,x.clean,y.clean,Bool.and_self]
  · simp only [Batch.trace,x.pivots,y.pivots]
  · simp only [Batch.trace,x.descents,y.descents]
  · simp only [Batch.trace,List.length_append,x.sites,y.sites]
  · simp only [Batch.trace,tally_append,x.columns,y.columns]

def Tail (a : Input) (i z : Nat) : Prop :=
  tally ((evaluate a).sites.drop i) = z

theorem cut {a : Input} {i k x y : Nat}
    (head : tally (((evaluate a).sites.drop i).take k) = x)
    (tail : Tail a (i + k) y) : Tail a i (x + y) := by
  unfold Tail at *
  rw [← head, ← tail, ← List.drop_drop, ← tally_append, List.take_append_drop]

def basic (a : Input) (p d n : Nat) : Bool :=
  let r := evaluate a
  r.ok && (r.pivots == p) && (r.descents == d) && (r.sites.length == n)

theorem single {a : Input} {p d n z : Nat}
    (h : basic a p d n = true) (hs : Tail a 0 z) :
    Checked (.single a) 1 p d n z := by
  simp only [basic, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨rfl, h.1.1.1, h.1.1.2,h.1.2,h.2, ?_⟩
  simpa only [Batch.trace,Tail,List.drop_zero] using hs

end Counted
