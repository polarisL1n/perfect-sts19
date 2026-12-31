import PerfectSTS19.Compact

/-!
# Action code attaining the minimum without a prescribed maximum depth

The pair table is shared with the depth-seven variant. Here all action
lengths happen to be at most eight. The low byte selects a ten-bit word
whose low six bits are a witness and whose next four bits are a width.
The untrusted encoder and the code-length analysis are independent of
this instantiation of the abstract decoder theorem.
-/

namespace Sts19

namespace Eight

def actions : Nat := 0x889774e0807d5254908088523448807d11144080881764e0807cd254908087d23448807c91144080879774e0807c5254908087523448807c11144080871764e0807bd254908086d23448807b91144080869774e0807b5254908086523448807b11144080861764e0807ad254908085d23448807a91144080859774e0807a5254908085523448807a11144080851764e08079d254908084d2344880799114408083d774e0807d5254908083923448807d11144080835764e0807cd254908083123448807c9114408082d774e0807c5254908082923448807c11144080825764e0807bd254908082123448807b9114408081d774e0807b5254908081923448807b11144080815764e0807ad254908081123448807a9114408080d774e0807a5254908080923448807a11144080805764e08079d254908080123448807991144080

def entry (data : Nat) : Nat :=
  Nat.shiftRight actions (Nat.mul 10 (Nat.land data 255))

end Eight

def eightDecoder : Decoder where
  pivot c := Nat.shiftRight Compact.pairs (Nat.mul 8 (Nat.land c 127))
  afterPivot c := Nat.shiftRight c 7
  descend c := Nat.beq (Nat.land c 3) 0
  afterDescend c := Nat.shiftRight c 2
  witness c := Nat.land (Eight.entry c) 63
  afterWitness c := Nat.shiftRight c (Nat.land (Nat.shiftRight (Eight.entry c) 6) 15)

theorem eightCertified {s : Nat × Nat} (data : Nat)
    (h : eightDecoder.accepts 34 s data = true) : Dead s :=
  eightDecoder.sound 34 data h

end Sts19
