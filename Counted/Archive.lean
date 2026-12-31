import Counted.Shard00
import Counted.Shard01
import Counted.Shard02
import Counted.Shard03
import Counted.Shard04
import Counted.Shard05
import Counted.Shard06
import Counted.Shard07
import Counted.Shard08
import Counted.Shard09
import Counted.Shard10
import Counted.Shard11
import Counted.Shard12
import Counted.Shard13
import Counted.Shard14
import Counted.Shard15
import Counted.Shard16
import Counted.Shard17
import Counted.Shard18
import Counted.Shard19
import Counted.Shard20
import Counted.Shard21
import Counted.Shard22
import Counted.Shard23
import Counted.Shard24
import Counted.Shard25
import Counted.Shard26
import Counted.Shard27
import Counted.Shard28
import Counted.Shard29
import Counted.Shard30
import Counted.Shard31
import Counted.Shard32
import Counted.Shard33
import Counted.Shard34
import Counted.Shard35
import Counted.Shard36
import Counted.Shard37
import Counted.Shard38
import Counted.Shard39
import Counted.Shard40
import Counted.Shard41
import Counted.Shard42
import Counted.Shard43
import Counted.Shard44
import Counted.Shard45
import Counted.Shard46
import Counted.Shard47

namespace Counted

set_option maxRecDepth 200000
set_option maxHeartbeats 950000000

def archive : Batch := (.pair (.pair (.pair (.pair (.pair group00 (.pair group01 group02)) (.pair group03 (.pair group04 group05))) (.pair (.pair group06 (.pair group07 group08)) (.pair group09 (.pair group10 group11)))) (.pair (.pair (.pair group12 (.pair group13 group14)) (.pair group15 (.pair group16 group17))) (.pair (.pair group18 (.pair group19 group20)) (.pair group21 (.pair group22 group23))))) (.pair (.pair (.pair (.pair group24 (.pair group25 group26)) (.pair group27 (.pair group28 group29))) (.pair (.pair group30 (.pair group31 group32)) (.pair group33 (.pair group34 group35)))) (.pair (.pair (.pair group36 (.pair group37 group38)) (.pair group39 (.pair group40 group41))) (.pair (.pair group42 (.pair group43 group44)) (.pair group45 (.pair group46 group47))))))
theorem archive_checked : Checked archive 498 757602 757104 2037386 0x1f168a694429598484fb43522cd848ae0d064aa0720b81c6d906d8c00518d01363004b8b0134dc04a6b014114051e501373c04f73015d5004e9201338c04fb001370004fdb01402400000000000000000140e805baa014700053ea012ca80514801425c04cca0118d0044370104c003dcc00bdc403b5000da5804ba4000000000000000000469000b7080362c00de6c031d900ed7003c4300fa5804369012840047b40123f8065b401721806aec016950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002adb00b86c02b1300b3600277e00ac2c02b6200a10c026dd009f0c024c300930c01ca3008cc801fdb00a324000000000000000000957001c830088540212c00786c02280008bd0023f00096e402706009a3c0266400c35002ce100cc3402d700000000000000000004ec1012c9c0495a012a0c0483a01374c04f85012d8004ceb0151b004c54012a7004d00012c4404cbb013384000000000000000000d0c00352000cac0034a900bac00330100cd5c030af00bd08030cb00b66002deb009eb002ef800aeec035210000000000000000002fba0099e002c3800ae780270900b0bc02ce100b61c02ebf00bdd002ea600b8400387f00d51803bb900dd201bc5806ea041ab3b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b1f02790b09a6840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000276e509a1dc28afe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e6301395404aa240418900fbd003cd100f92c03b690102e80429e00fbb8040b1011f4003fff00f8a00418900fb50041ba01028416a3a05dcb01650800a4e002c8b00a57802b0b0097ac0298a00a77c026ba0096140265d008d840237d006e84021af007bb40274a05b6e01639605ecd0023fb006e18020bf00805c01d080084f00218d008abc024790096b40250d00943c02f0400ad4c0315a00af1420d620833781f9f80313f00b5cc02c4500b52002b0a00bc3c02f5380b92a02e5b80c85f02ebd00bbb00309d40bed00323d40c80e0b996c2f43e0b6bfc08a5702527808e55024780082760227bc088fc021b400806601f14407b3201dd1806eb301d87c0758f022bd82ec0f0b7c0c306db0204c00671d01bc740746c01a7140764401d5900782f01e8f40827b01f908080670273000992d02925809a7e :=
  (Checked.pair (Checked.pair (Checked.pair (Checked.pair (Checked.pair group00_checked (Checked.pair group01_checked group02_checked)) (Checked.pair group03_checked (Checked.pair group04_checked group05_checked))) (Checked.pair (Checked.pair group06_checked (Checked.pair group07_checked group08_checked)) (Checked.pair group09_checked (Checked.pair group10_checked group11_checked)))) (Checked.pair (Checked.pair (Checked.pair group12_checked (Checked.pair group13_checked group14_checked)) (Checked.pair group15_checked (Checked.pair group16_checked group17_checked))) (Checked.pair (Checked.pair group18_checked (Checked.pair group19_checked group20_checked)) (Checked.pair group21_checked (Checked.pair group22_checked group23_checked))))) (Checked.pair (Checked.pair (Checked.pair (Checked.pair group24_checked (Checked.pair group25_checked group26_checked)) (Checked.pair group27_checked (Checked.pair group28_checked group29_checked))) (Checked.pair (Checked.pair group30_checked (Checked.pair group31_checked group32_checked)) (Checked.pair group33_checked (Checked.pair group34_checked group35_checked)))) (Checked.pair (Checked.pair (Checked.pair group36_checked (Checked.pair group37_checked group38_checked)) (Checked.pair group39_checked (Checked.pair group40_checked group41_checked))) (Checked.pair (Checked.pair group42_checked (Checked.pair group43_checked group44_checked)) (Checked.pair group45_checked (Checked.pair group46_checked group47_checked))))))

#print axioms archive_checked
end Counted
