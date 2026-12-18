import Uniform2754OutsideTripleSparsePoint
import Uniform2754OutsideTripleTensorAssignment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts PhysicalRanks Batch Paths Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

theorem singleAssignment {m n : ℕ} (k : Fin 3) (r : Ticket) (v : Fin m ↪ Fin n)
    (T : Fin m → ℕ) (Q : Fin m → Site → Prop) (ht : ∀ i,T i ≤ 29)
    (one : ∀ i x y,Q i x → Q i y → x=y) :
    (avg fun a : Bucket n => Masks.ind (∀ i,Q i ((Event.path k (a (v i))).site (T i))) *
       Masks.ind (guardEvent k n a r)) ≤
      (∏ i,marginal k (T i) * (2050/2048)) * avg (fun a => Masks.ind (guardEvent k n a r)) :=
  assignmentBound k r (fun i x => Q i ((Event.path k x).site (T i))) v _
    (fun i z => sparsePoint k (ht i) _ (one i) z)

#print axioms singleAssignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
