import Uniform2754CompleteBlend
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

/-- Evaluating at one bounds every digit, so the base can be chosen
locally without a global estimate on the size of the input grid. -/
def blendBase (n : ℕ) (T : Grid) (i x b v : ℕ) :=
  blendWord 1 n T i x b v + 1

def blendRead (n : ℕ) (T : Grid) (i x b v l : ℕ) :=
  let R := blendBase n T i x b v
  _root_.Alias29.Radix.unpack R (blendWord R n T i x b v) l

theorem blend_read (n : ℕ) (T : Grid) (i x b v l : ℕ) (hv : v ≤ n) (hl : l ≤ v) :
    blendRead n T i x b v l = blend n T i x b v l := by
  have total : blendWord 1 n T i x b v = ∑ j ∈ range (v+1), blend n T i x b v j := by
    rw [← blend_pack 1 n T i x b v hv]
    simp [_root_.Alias29.Radix.encode]
  unfold blendRead
  dsimp only
  rw [← blend_pack _ n T i x b v hv]
  refine _root_.Alias29.Radix.extract (blendBase n T i x b v) (Nat.succ_pos _) (v+1)
    (blend n T i x b v) ?_ l (Nat.lt_succ_of_le hl)
  intro j hj
  rw [blendBase,total]
  exact Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))

def readReuse (n : ℕ) (T : Grid) (w : Rolling.Census) :=
  w.a.factorial * ∑ j ∈ range (w.a+1), (w.c+j).choose j *
    blendRead n T w.centers w.b (w.c+j) (w.d+(w.a-j)) (w.a-j)

theorem read_reuse (T : Grid) (w : Rolling.Census) (hw : w.load ≤ n) :
    readReuse n T w = reuseGrid n T w := by
  rw [readReuse,reuse_blend]
  refine congrArg (w.a.factorial * ·) (sum_congr rfl fun j _ => ?_)
  unfold Rolling.Census.load at hw
  rw [blend_read _ _ _ _ _ _ _ (by omega) (by omega)]

#print axioms read_reuse

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
