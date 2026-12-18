import Uniform2754ChainRepairDifference
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths
abbrev Fare := ℕ → ℕ → ℕ → ℚ
def asAsk (X : Fare) : Ask := fun N a i M => X i (N-a) M.card
def kernel (j : Fin 11) (X : Fare) (k h : ℕ) :=
  ∑ d∈range (h+1), (h.choose d : ℚ) * uniformPrice j (asAsk X) (k+h) k d

theorem kernelEq (j : Fin 11) (X : Fare) (k h : ℕ) :
    kernel j X k h=∑ m : Masks.Mask,∑ d∈range (h+1),∑ u∈range (k+1),∑ v∈range (d+1),
       ((h.choose d:ℚ)*moment8 k d u v j m) * delta8 (X (u+v) (h-d)) (degree4 m) := by
  rw [kernel,sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [momentEq,momentPrice,←flags.sum_comp]
  simp only [mul_sum]
  refine sum_congr rfl fun S _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [diffCost _ _ (X (u+v) (h-d)) (fun S => by simp [asAsk,show k+h-(k+d)=h-d by omega])
      S 4 (by simpa using card_le_univ S),←mul_assoc]
  simp [flags,flagDegree]

theorem deltaKernel (j : Fin 11) (X : Fare) (k h a : ℕ) :
    delta8 (fun m => kernel j (fun i l n => X i l (m+n)) k h) a =
      ∑ m : Masks.Mask,∑ d∈range (h+1),∑ u∈range (k+1),∑ v∈range (d+1),
       ((h.choose d:ℚ)*moment8 k d u v j m) * delta8 (X (u+v) (h-d)) (a+degree4 m) := by
  simp only [kernelEq]
  rw [deltaSum _ (fun m x => ∑ d∈range (h+1),∑ u∈range (k+1),∑ v∈range (d+1),
       ((h.choose d:ℚ)*moment8 k d u v j m) *
       delta8 (fun n => X (u+v) (h-d) (x+n)) (degree4 m))]
  refine sum_congr rfl fun m _ => ?_
  rw [deltaSum _ (fun d x => ∑ u∈range (k+1),∑ v∈range (d+1),
       ((h.choose d:ℚ)*moment8 k d u v j m) *
       delta8 (fun n => X (u+v) (h-d) (x+n)) (degree4 m))]
  refine sum_congr rfl fun d _ => ?_
  rw [deltaSum _ (fun u x => ∑ v∈range (d+1),
       ((h.choose d:ℚ)*moment8 k d u v j m) *
       delta8 (fun n => X (u+v) (h-d) (x+n)) (degree4 m))]
  refine sum_congr rfl fun u _ => ?_
  rw [deltaSum _ (fun v x => ((h.choose d:ℚ)*moment8 k d u v j m) *
       delta8 (fun n => X (u+v) (h-d) (x+n)) (degree4 m))]
  refine sum_congr rfl fun v _ => ?_
  rw [deltaMul _ (fun x => delta8 (fun n => X (u+v) (h-d) (x+n)) (degree4 m)),deltaTwice]
#print axioms deltaKernel

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

