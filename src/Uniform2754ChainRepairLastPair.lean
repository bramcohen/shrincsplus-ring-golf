import Uniform2754ChainRepairKernel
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

def unitFee (a b : ℕ) : ℚ := if a+b≤4 then merged a b else 0

def endFare : Fare := fun i l m =>
  ∑ a ∈ range (i+1),∑ b ∈ range (l+1),
    ((i.choose a:ℚ) * l.choose b * unitFee a b) * polyPrice (l-b) m

theorem deltaEnd (i l d : ℕ) :
    delta8 (endFare i l) d=terminalPrice8 d i l := by
  unfold endFare terminalPrice8
  rw [deltaSum _ (fun a m => ∑ b ∈ range (l+1),
    ((i.choose a:ℚ) * l.choose b * unitFee a b) * polyPrice (l-b) m)]
  refine sum_congr rfl fun a _ => ?_
  rw [deltaSum _ (fun b m => ((i.choose a:ℚ) * l.choose b * unitFee a b) * polyPrice (l-b) m)]
  refine sum_congr rfl fun b _ => ?_
  rw [deltaMul _ (fun m => (polyPrice (l-b) m:ℚ))]
  simp only [unitFee,grade8]
  split <;> ring

def firstFare : Fare := fun k h m => kernel 10 (fun i l n => endFare i l (m+n)) k h

theorem deltaFirst (k h d : ℕ) :
    delta8 (firstFare k h) d = ∑ m,back8 (d+degree4 m) k h m := by
  unfold firstFare
  rw [deltaKernel 10 endFare]
  simp only [deltaEnd,back8]

theorem twoKernels (k h : ℕ) :
    table8 k h = kernel 9 firstFare k h := by
  rw [kernelEq]
  simp only [deltaFirst,table8,mix8,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
#print axioms twoKernels

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

