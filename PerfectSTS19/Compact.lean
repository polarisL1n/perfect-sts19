import PerfectSTS19.Decoder

/-!
# A shorter representation for the same pivot trees

The low seven bits select a pair or a prefix entry. Table entries are
little-endian. Bits 0..5 of an action entry carry an obstruction, bits 6..8
give the length consumed. A low 00 is the child token. Table construction
and bit-length accounting are in generator/compact.py. These constants
affect acceptance and running time, never soundness.
-/

namespace Sts19

namespace Compact

def pairs : Nat := 0xefdfcfbfaf9f8f7f6f5f4f3f2f1f0fdecebeae9e8e7e6e5e4e3e2e1e0ecdbdad9d8d7d6d5d4d3d2d1d0dbcac9c8c7c6c5c4c3c2c1c0cab9b8b7b6b5b4b3b2b1b0b9a8a7a6a5a4a3a2a1a0a897969594939291909786858483828180867574737271707564636261606453525150534241404231303120201

def actions : Nat := 0xfaf8b9e80bc5deec80fa7879c80894922080f9f839a80b2d46c680f977f9880894922080f8f7b9680bc5deec80f87779480894922080f7f739280b2d46c680f776f9080894922080f6f6b8e80bc5deec80f67678c80894922080f5f638a80b2d46c680f575f8880894922080f4f5b8680bc5deec80f47578480894922080f3f538280b2d46c680f374f8080894922080

/-- Do not mask unused high bits of the table here. Each consumer masks
the part it needs. -/
def entry (data : Nat) : Nat :=
  Nat.shiftRight actions (Nat.mul 9 (Nat.land data 127))

end Compact

def compactDecoder : Decoder where
  pivot c := Nat.shiftRight Compact.pairs (Nat.mul 8 (Nat.land c 127))
  afterPivot c := Nat.shiftRight c 7
  descend c := Nat.beq (Nat.land c 3) 0
  afterDescend c := Nat.shiftRight c 2
  witness c := Nat.land (Compact.entry c) 63
  afterWitness c := Nat.shiftRight c (Nat.land (Nat.shiftRight (Compact.entry c) 6) 7)

/-- This works in place of the upstream theorem for the recoded suffixes. -/
theorem compactCertified {s : Nat × Nat} (data : Nat)
    (h : compactDecoder.accepts 34 s data = true) : Dead s :=
  compactDecoder.sound 34 data h

end Sts19
