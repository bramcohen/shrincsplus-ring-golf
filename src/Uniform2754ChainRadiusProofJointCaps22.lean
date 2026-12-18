import Uniform2754ChainRadiusProofJointEnvelope22Grid
namespace RadiusMini.R22Grid
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 400000

def rowFor (y z : Nat) (a b c d : Bool) : List Group :=
  [⟨8-y-z,1,1,0,1⟩,⟨z-c.toNat-d.toNat,1,2,0,1⟩,⟨c.toNat,1,4,0,1⟩,⟨d.toNat,1,8,0,1⟩,
   ⟨y-a.toNat-b.toNat,2,2,0,1⟩,⟨a.toNat,4,4,0,1⟩,⟨b.toNat,8,8,0,1⟩]

def wide := 0x10448a743e072a125f148376debc6b42734dc3377423c118b89297d8b22079afe36995af90
def narrow := 0xfea1f5769afef566934b954025a8f5147e14efb557dd1736e4bc7f0300b095e08f0e6ea14
def top (y z : Nat) := if y ≤ 4 ∧ z ≤ 4 then narrow else wide

theorem band : ∀ y z : Fin 9, y.val + z.val ≤ 8 →
    ∀ a b c d : Bool, a.toNat+b.toNat ≤ y.val → c.toNat+d.toNat ≤ z.val →
    limb radix (rev*pack 29 radix (rowFor y.val z.val a b c d)) 232 ≤ top y.val z.val := by
  decide +kernel
#print axioms band
end RadiusMini.R22Grid
