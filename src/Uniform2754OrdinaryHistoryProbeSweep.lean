import Uniform2754OrdinaryHistoryProbeWeight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Debt
variable {n : ℕ} (j : ℕ) (k : Fin 3) (x : Routes n)
def sweep : ℕ → Pending → ℚ
  | 0 => rest k x 44 (lastRoll k x)
  | d+1 => fun a =>
    let i : Fin 11 := ⟨10-d,by omega⟩
    byTablePrice k (skeleton x) i (fun m => advance j k (skeleton x) i m (sweep d) a)
def remain (d : ℕ) := univ.filter fun i : Fin 11 => 11-d ≤ i.val

theorem sweepRate (d : ℕ) (h : d ≤ 11) :
    sweep j k x d = rest k x (4*(11-d)) ((∏ b ∈ remain d,charge j k x b) * lastRoll k x) := by
  induction d with
  | zero =>
    have e : remain 0=∅ := by ext i;simp [remain]
    rw [sweep,e,prod_empty,one_mul]
  | succ d ih =>
    let i : Fin 11 := ⟨10-d,by omega⟩
    have e : remain (d+1)=insert i (remain d) := by
      ext z
      simp only [remain,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,i]
      omega
    have g : i ∉ remain d := by simp [remain,i];omega
    have w : sweep j k x (d+1) = transfer j k x i (sweep j k x d) := by
      funext a
      rw [sweep,transfer]
      exact (exactTable k (skeleton x) i (fun m => advance j k (skeleton x) i m (sweep j k x d) a)).symm
    rw [w,ih (by omega),show 4*(11-d)=4*i.val+4 by dsimp [i];omega,transferRate,
      e,prod_insert g,mul_assoc,show 4*(11-(d+1))=4*i.val by dsimp [i];omega]

theorem sweepTotal (hj : j<44) (n : ℕ) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun y : Routes n => sweep j k y 11 (fun _ => False)) := by
  rw [onlyRoutes k j hj]
  apply congrArg (fun z => Load.unitCap k * z)
  apply congrArg avg
  funext y
  have e : remain 11=univ := by ext i;simp [remain]
  rw [sweepRate _ _ _ _ (by decide),e,totalCharge _ _ _ hj,routeFee,guardPrice,rest]
  simp [Masks.ind,paid]

#print axioms sweepTotal
end Debt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
