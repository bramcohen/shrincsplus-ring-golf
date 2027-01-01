import HeavyMeetingTrack2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {R L : Type} [Fintype L] (b : Read.Word) (x : L → Draw R)

def readTotal := ∑ i, (reads (x i).1 b (x i).2.2).card
def share : ℚ := 2^readTotal b x / 16^Fintype.card L

theorem share_eq : share b x =
    Read.weight (fun i => (x i).1) (fun _ => b) (fun i => (x i).2.2) := by
  simp only [share,readTotal,Read.weight,paddingWeight,prod_div_distrib,
    prod_pow_eq_pow_sum,prod_const,card_univ]

theorem same_read (p : L → Read.Word) (h : p ∈ pads b x) :
    readTotal b (replaceBits x p) = readTotal b x := by
  refine sum_congr rfl fun i _ => ?_
  simp only [replaceBits,read_length,stop_eq ((pads_iff b x p).mp h i)]

theorem share_sum (S : Finset (L → Draw R)) (ok : ∀ p ∈ pads b x, replaceBits x p ∈ S) :
    ∑ y ∈ S.filter (tracks b x), share b y = 1 := by
  rw [fibre b x S ok,sum_image (replace_inj x).injOn]
  calc
    _ = ∑ _p ∈ pads b x, share b x := by
      refine sum_congr rfl fun p hp => ?_
      simp only [share,same_read b x p hp]
    _ = 1 := by
      rw [sum_const,nsmul_eq_mul,share_eq]
      exact family_unit (fun i => (x i).1) (fun _ => b) (fun i => (x i).2.2)

#print axioms share_eq
#print axioms same_read
#print axioms share_sum
end Meeting
end
end Uniform2752.Heavy.Middle
