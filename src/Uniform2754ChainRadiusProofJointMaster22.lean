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
import Uniform2754ChainRadiusProofJointExpanded22x15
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

theorem exactNormal : ∀ m : Fin 16,m ≠ 4 → m ≠ 8 → ∀ i : Fin 8,
    fold22 22 (2^1440) true (slots22 m) (15+i.val) = (normal m)[15+i.val]?.getD 0
  | 0, _, _ => exact0
  | 1, _, _ => exact1
  | 2, _, _ => exact2
  | 3, _, _ => exact3
  | 4, h4, _ => (h4 rfl).elim
  | 5, _, _ => exact5
  | 6, _, _ => exact6
  | 7, _, _ => exact7
  | 8, _, h8 => (h8 rfl).elim
  | 9, _, _ => exact9
  | 10, _, _ => exact10
  | 11, _, _ => exact11
  | 12, _, _ => exact12
  | 13, _, _ => exact13
  | 14, _, _ => exact14
  | 15, _, _ => exact15
  | ⟨i+16,h⟩, _, _ => by omega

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

theorem exactSide2 : ∀ t : Nat,t ≤ 5 ∨ t=10 ∨ t=11 → exactSingle 2 t (side2 t)
  | 0, _ => cert2x0
  | 1, _ => cert2x1
  | 2, _ => cert2x2
  | 3, _ => cert2x3
  | 4, _ => cert2x4
  | 5, _ => cert2x5
  | 6, _ => by omega
  | 7, _ => by omega
  | 8, _ => by omega
  | 9, _ => by omega
  | 10, _ => cert2x10
  | 11, _ => cert2x11
  | t+12, _ => by omega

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

theorem exactSide3 : ∀ t : Nat,t ≤ 5 ∨ t=10 ∨ t=11 → exactSingle 3 t (side3 t)
  | 0, _ => cert3x0
  | 1, _ => cert3x1
  | 2, _ => cert3x2
  | 3, _ => cert3x3
  | 4, _ => cert3x4
  | 5, _ => cert3x5
  | 6, _ => by omega
  | 7, _ => by omega
  | 8, _ => by omega
  | 9, _ => by omega
  | 10, _ => cert3x10
  | 11, _ => cert3x11
  | t+12, _ => by omega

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
def seed (s p : Nat) (m : Fin 16) (j : Nat) :=
  add (s+p) fun u =>
    WarmCore.amount (WarmCore.Cube16B8.data (s+p) p 0) (m.val*(s+p+1)+u) * 2048^u *
      (if u ≥ 6 then if j=0 then den*2048^(s+p-u) else 0
       else sleep u (s+p-u) (s+p-u) j)
def strip (s p B : Nat) (m : Fin 16) :=
  add (22-(s+p)) fun j => seed s p m j * B^j
def build (B s p D : Nat) (m : Fin 16) :=
  (add (14-s) fun a => mulDown (14-s) a * jet B (s+p) D a m * (2048*B+8)^(14-s-a)) *
    strip s p B m * (2048*B+1)^(8-p-D)
def quoteAt (s p D : Nat) (m : Fin 16) :=
  (build base s p D m / base^(22-(s+p)) % base) * (2048^(3*22) * mulDown D D)
def validate (s p D w : Nat) :=
  (∀ m : Fin 16,build 1 s p D m < base) ∧
  ((List.finRange 16).map (quoteAt s p D)).sum * 2^320 ≤ w *
    (2^500*(2^42)^44*den*2048^88)

#print axioms exactNormal
#print axioms exactSide2
#print axioms exactSide3
end RadiusMini.Extended
