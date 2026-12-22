import Uniform2754CompleteBlendRead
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

/-- The second binomial transform retains y labels from b and D labels
from the blended windows. Write L for the number not retained in D. -/
def layer (n : ℕ) (T : Grid) (i x L D b : ℕ) :=
  blendRead n T i x b (D+(L-b)) (L-b)

def mixed (n : ℕ) (T : Grid) (i x L D y : ℕ) :=
  ∑ b ∈ range (L+1), b.choose y * layer n T i x L D b

theorem mixed_reuse (T : Grid) (w : Rolling.Census) (hw : w.load ≤ n) :
    reuseGrid n T w =
      w.a.factorial * mixed n T w.centers w.b (w.c+w.a) w.d w.c := by
  rw [← read_reuse T w hw,readReuse,mixed]
  apply congrArg (w.a.factorial * ·)
  let keep := (range (w.c+w.a+1)).filter (fun b => w.c ≤ b)
  trans ∑ b ∈ keep, b.choose w.c * layer n T w.centers w.b (w.c+w.a) w.d b
  · refine sum_bij' (fun j _ => w.c+j) (fun b _ => b-w.c) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [keep,mem_filter,mem_range] at hj ⊢
      omega
    · intro b hb
      simp only [keep,mem_filter,mem_range] at hb ⊢
      omega
    · exact fun j _ => Nat.add_sub_cancel_left _ _
    · exact fun b hb => Nat.add_sub_of_le (mem_filter.mp hb).2
    intro j _
    rw [layer,Nat.add_sub_add_left,← Nat.choose_symm (Nat.le_add_left j w.c),
      Nat.add_sub_cancel]
  apply sum_subset (filter_subset _ _)
  intro b hb no
  have h : b < w.c := lt_of_not_ge fun le => no (mem_filter.mpr ⟨hb,le⟩)
  rw [Nat.choose_eq_zero_of_lt h,zero_mul]

def reuseWord (R n : ℕ) (T : Grid) (i x L D : ℕ) :=
  ∑ b ∈ range (L+1), (1+R)^b * layer n T i x L D b

theorem choose_word (R b L : ℕ) (hb : b ≤ L) :
    (∑ y ∈ range (L+1), b.choose y * R^y) = (1+R)^b := by
  rw [←sum_subset (range_mono (Nat.succ_le_succ hb))]
  · rw [add_comm 1 R,add_pow]
    simp only [one_pow,mul_one,Nat.cast_id,mul_comm]
  intro y _ no
  have h : b < y := by simp only [mem_range] at no; omega
  rw [Nat.choose_eq_zero_of_lt h,zero_mul]

theorem mixed_pack (R n : ℕ) (T : Grid) (i x L D : ℕ) :
    _root_.Alias29.Radix.encode R (L+1) (mixed n T i x L D) =
      reuseWord R n T i x L D := by
  simp only [_root_.Alias29.Radix.encode,mixed,sum_mul,reuseWord]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [← choose_word R b L (Nat.le_of_lt_succ (mem_range.mp hb)),sum_mul]
  exact sum_congr rfl fun _ _ => by ring

#print axioms mixed_pack

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
