import Uniform2754ChainRadiusProofJointBatched22
import Uniform2754ChainWarmProofTraceCube16B8
import Uniform2754ChainRadiusProofJointExpanded22x0
import Uniform2754ChainRadiusProofJointExpanded22x1
import Uniform2754ChainRadiusProofJointExpanded22x2
import Uniform2754ChainRadiusProofJointExpanded22x3
import Uniform2754ChainRadiusProofJointExpanded22x5
import Uniform2754ChainRadiusProofJointExpanded22x6
import Uniform2754ChainRadiusProofJointExpanded22x7
import Uniform2754ChainRadiusProofJointExpanded22x9
import Uniform2754ChainRadiusProofJointExpanded22x10
import Uniform2754ChainRadiusProofJointExpanded22x11
import Uniform2754ChainRadiusProofJointExpanded22x12
import Uniform2754ChainRadiusProofJointExpanded22x13
import Uniform2754ChainRadiusProofJointExpanded22x14
import Uniform2754ChainRadiusProofJointExpanded22Pilot
import Uniform2754ChainRadiusProofJointSolo22x2x0
import Uniform2754ChainRadiusProofJointSolo22x2x1
import Uniform2754ChainRadiusProofJointSolo22x2x2
import Uniform2754ChainRadiusProofJointSolo22x2x3
import Uniform2754ChainRadiusProofJointSolo22x2x4
import Uniform2754ChainRadiusProofJointSolo22x2x5
import Uniform2754ChainRadiusProofJointSolo22x2x10
import Uniform2754ChainRadiusProofJointSolo22x2x11
import Uniform2754ChainRadiusProofJointSolo22x3x0
import Uniform2754ChainRadiusProofJointSolo22x3x1
import Uniform2754ChainRadiusProofJointSolo22x3x2
import Uniform2754ChainRadiusProofJointSolo22x3x3
import Uniform2754ChainRadiusProofJointSolo22x3x4
import Uniform2754ChainRadiusProofJointSolo22x3x5
import Uniform2754ChainRadiusProofJointSolo22x3x10
import Uniform2754ChainRadiusProofJointSolo22x3x11
namespace RadiusMini.Extended
open WarmMini RadiusMini.Trial RadiusMini.Card
set_option maxRecDepth 40000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 1500000
def normal : Fin 16 → List Nat
 | 0 => full0
 | 1 => full1
 | 2 => full2
 | 3 => full3
 | 5 => full5
 | 6 => full6
 | 7 => full7
 | 9 => full9
 | 10 => full10
 | 11 => full11
 | 12 => full12
 | 13 => full13
 | 14 => full14
 | 15 => full15
 | _ => []
def side2 : Nat → List Nat
 | 0 => solo2x0
 | 1 => solo2x1
 | 2 => solo2x2
 | 3 => solo2x3
 | 4 => solo2x4
 | 5 => solo2x5
 | 10 => solo2x10
 | 11 => solo2x11
 | _ => []
def side3 : Nat → List Nat
 | 0 => solo3x0
 | 1 => solo3x1
 | 2 => solo3x2
 | 3 => solo3x3
 | 4 => solo3x4
 | 5 => solo3x5
 | 10 => solo3x10
 | 11 => solo3x11
 | _ => []
def branch (live : Nat) := if live ≤ 5 then live else if live ≤ 10 then 10 else 11
def rear (m : Fin 16) (live e a j : Nat) :=
 if m=4 then limb (2^1440) ((side2 (branch live))[e]?.getD 0) (a*23+j)
 else if m=8 then limb (2^1440) ((side3 (branch live))[e]?.getD 0) (a*23+j)
 else if e ≤ 14 then limb (2^928) (stored m e) (a*15+j)
 else limb (2^1440) ((normal m)[e]?.getD 0) (a*23+j)
def revRear (B live e a : Nat) (m : Fin 16) :=
 add e fun k => rear m live e a k * B^(e-k)
def jet (B live D a : Nat) (m : Fin 16) :=
 add D fun y =>
  let e := D-y+a
  revFront B D y * (WarmMini.via e fun i => revRear B live i a m) * (2^42)^(44-(D+e))
end RadiusMini.Extended
