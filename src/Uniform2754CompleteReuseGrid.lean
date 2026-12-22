import Uniform2754CompleteWithdraw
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

def before (w : Rolling.Census) (j d : ℕ) : Rolling.Census :=
  ⟨w.centers,w.b,w.c+j,w.d+(w.a-j)-d,d⟩

abbrev Pull := Σ _ : Rolling.Census, Σ _ : ℕ, ℕ

def fromRows (n : ℕ) : Finset Pull :=
  (allCensus n).sigma fun p => (range (p.b+1)).sigma fun _ => range (p.c+p.d+1)

def toRows (n : ℕ) : Finset Pull :=
  (allCensus n).sigma fun w => (range (w.a+1)).sigma fun j => range (w.d+(w.a-j)+1)

def forwardPull (x : Pull) : Pull :=
  ⟨withdraw x.1 x.2.1 x.2.2,x.2.1,x.1.d⟩

def backPull (x : Pull) : Pull :=
  ⟨before x.1 x.2.1 x.2.2,x.2.1,x.1.a-x.2.1⟩

theorem forward_mem (x : Pull) (h : x ∈ fromRows n) : forwardPull x ∈ toRows n := by
  rcases x with ⟨p,j,l⟩
  simp only [fromRows,toRows,mem_sigma,mem_range,mem_allCensus,forwardPull,withdraw,
    Rolling.Census.load] at h ⊢
  omega

theorem back_mem (x : Pull) (h : x ∈ toRows n) : backPull x ∈ fromRows n := by
  rcases x with ⟨w,j,d⟩
  simp only [fromRows,toRows,mem_sigma,mem_range,mem_allCensus,backPull,before,
    Rolling.Census.load] at h ⊢
  omega

theorem back_forward (x : Pull) (h : x ∈ fromRows n) : backPull (forwardPull x) = x := by
  rcases x with ⟨⟨i,a,b,c,d⟩,j,l⟩
  simp only [fromRows,mem_sigma,mem_range] at h
  have e : b-j+j=b := by omega
  have t : c+d-l+l-d=c := by omega
  simp only [forwardPull,backPull,withdraw,before,t,e,Nat.add_sub_cancel_left]

theorem forward_back (x : Pull) (h : x ∈ toRows n) : forwardPull (backPull x) = x := by
  rcases x with ⟨⟨i,a,b,c,d⟩,j,u⟩
  simp only [toRows,mem_sigma,mem_range] at h
  have e : j+(a-j)=a := by omega
  have t : d+(a-j)-u+u-(a-j)=d := by omega
  simp only [forwardPull,backPull,withdraw,before,t,e,Nat.add_sub_cancel]

def reuseGrid (n : ℕ) (T : Grid) : Grid := fun w =>
  ∑ j ∈ range (w.a+1), ∑ d ∈ range (w.d+(w.a-j)+1),
    T (before w j d) * reuseNum n (before w j d) j (w.a-j)

theorem reuse_grid_sum (n : ℕ) (T F : Grid) :
    (∑ p ∈ allCensus n, ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
      T p * reuseNum n p j l * F (withdraw p j l)) =
      ∑ w ∈ allCensus n, reuseGrid n T w * F w := by
  let f := fun x : Pull => T x.1 * reuseNum n x.1 x.2.1 x.2.2
  have h : (∑ x ∈ fromRows n, f x * F (forwardPull x).1) =
      ∑ x ∈ toRows n, f (backPull x) * F x.1 := by
    refine sum_bij' (fun x _ => forwardPull x) (fun x _ => backPull x)
      forward_mem back_mem back_forward forward_back ?_
    intro x hx
    rw [back_forward x hx]
  simpa only [fromRows,toRows,sum_sigma,f,forwardPull,backPull,reuseGrid,sum_mul] using h

theorem withdraw_sum {W : MenuGrid} (h : KeepsHead W) (n d : ℕ) (T : Grid)
    (z : Rolling.Census) :
    rollNum n d W T (allCensus n) z =
      ∑ w ∈ allCensus n, reuseGrid n T w * transferAt n d W w z := by
  rw [←reuse_grid_sum n T (fun w => transferAt n d W w z),rollNum]
  refine sum_congr rfl fun p _ => ?_
  simp only [laneNum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [transfer_eq h d (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.le_of_lt_succ (mem_range.mp hl)),mul_sum]
  exact sum_congr rfl fun _ _ => by ring

#print axioms withdraw_sum

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
