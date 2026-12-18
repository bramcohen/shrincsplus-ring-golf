import Uniform2754ChainRepairSheet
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

namespace Sheet
variable {q z : ℕ} {E O : ℕ → ℕ → ℚ}
def applyBack (x : Sheet n) (q z : ℕ) (f : Finset (Fin n) → ℚ) :=
  avg (fun v => ∑ r∈menu q z 28 v x.A x.Y,
    floorCost 28 x.Y r x.T * f (final r)) * x.fee 28 q z

theorem monoBack (x : Sheet n) {f g : Finset (Fin n) → ℚ} (e : ∀ K,f K≤g K) :
    x.applyBack q z f ≤ x.applyBack q z g := by
  apply mul_le_mul_of_nonneg_right _ (x.positive _ _ _)
  refine avgMono fun v => sum_le_sum fun r _ => ?_
  exact mul_le_mul_of_nonneg_left (e _) (costLow _ _ _ _)

theorem sumBack {I : Type} (x : Sheet n) (R : Finset I) (f : I → Finset (Fin n) → ℚ) :
    (∑ i∈R,x.applyBack q z (f i))=x.applyBack q z (fun k => ∑ i∈R,f i k) := by
  unfold applyBack
  rw [←sum_mul,←avgLinear R (fun i v => ∑ r∈menu q z 28 v x.A x.Y,
    floorCost 28 x.Y r x.T * f i (final r))]
  refine congrArg (· * _) (congrArg avg ?_)
  funext v
  simp only [mul_sum]
  rw [sum_comm]

theorem master (x : Sheet n) :
    x.applyBack q z (fun K => terminalFee x.T K O) = x.fare 28 q z none O := by
  unfold applyBack fare playLine
  simp only [reduceCtorEq,IsEmpty.forall_iff,implies_true,filter_true]

theorem foldCost (p : Roles n) :
    avg (ordinaryCharge q z 28 E p) * p.fee q z 28 =
    (front p).applyBack q z (fun K => (back p).fare 32 q z (some K) E) := by
  rw [splitOrder]
  change _ * ((front p).fee 28 q z*(back p).fee 32 q z) =
    avg (fun v => ∑ r∈menu q z 28 v p.A p.ys.1, floorCost 28 p.ys.1 r (rest p) *
      (avg (fun w => endsHere q z E p w (some (final r))) * (back p).fee 32 q z)) *
      (front p).fee 28 q z
  rw [mul_comm ((front p).fee _ _ _),←mul_assoc]
  refine congrArg (· * _) ?_
  unfold avg
  rw [div_mul_eq_mul_div,sum_mul]
  simp only [sum_mul,mul_assoc]

theorem folded (h : fixed q z n 32 E O) (x : Sheet n) (R : Finset (Roles n))
    (a : ∀ p∈R,front p=x) :
    (∑ p∈R,avg (ordinaryCharge q z 28 E p) * p.fee q z 28) ≤ x.fare 28 q z none O := by
  have eq (p : Roles n) (e : p∈R) :
      avg (ordinaryCharge q z 28 E p) * p.fee q z 28 =
      x.applyBack q z (fun K => (back p).fare 32 q z (some K) E) := by
    rw [foldCost,a p e]
  rw [sum_congr rfl eq,sumBack x R (fun p K => (back p).fare 32 q z (some K) E),←master]
  apply monoBack
  intro K
  have u := h x.T K (R.image back) (by
    intro y m
    obtain ⟨p,e,rfl⟩ := mem_image.mp m
    rw [←a p e]
    rfl)
  rw [sum_image (show Set.InjOn back ↑R from fun p e r l => fromBoth ((a p e).trans (a r l).symm))] at u
  exact u
#print axioms folded
end Sheet
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

