import Uniform2754IncompletePathScanProof
import Uniform2754IncompletePathTightSpan
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.Discount
open _root_.Uniform2754.IncompleteCap
open _root_.Uniform2754.IncompletePhaseLoss
set_option maxHeartbeats 1400000
variable {q u : ℕ}

theorem heightsOfTable {z d : ℕ} {rows : List (Steps × Steps)}
    (h : tested q z u d rows) (T : List (List ℕ)) (table : (levels q 44).map enc = T)
    (check : ∀ i < 44, bound u (i+1+1) ≤ (T.getD (44-i-1) []).getD 0 0) :
    Heights q u where
  last := h.1.symm
  first := h.2.2.2.1
  totalLE i hi := (h.2.2.2.2 i hi).2
  sweepLE i hi := by
    rw [sweepU_tab q T table _ (by omega) (by omega)]
    exact check i hi

end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.Discount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill
open Contacts Wave.Cyclic
open _root_.Uniform2754.IncompletePhase _root_.Uniform2754.IncompletePhaseLoss

theorem windowOfTable {q u d : ℕ} {rows : List (Discount.Steps × Discount.Steps)}
    (h : Discount.tested q (Reentry.Ordinary2754.cap q) u d rows)
    (T : List (List ℕ)) (table : (levels q 44).map enc = T)
    (check : ∀ i < 44, Wave.bound u (i+1+1) ≤ (T.getD (44-i-1) []).getD 0 0) :
    WindowChecks q := by
  refine ⟨u,d,h.book,?_⟩
  intro t i ht lo hi short fresh
  have heights := Discount.heightsOfTable h T table check
  have a := (Discount.spanBounds heights (45-(i+1)) (by omega) (2^(i+1-t))).2
  rw [show 45-(i+1)+1=46-(i+1) by omega,show 45-(45-(i+1))=i+1 by omega] at a
  rw [tgt,if_pos (by omega : 1 ≤ i+1 ∧ i+1 ≤ 45)]
  exact a

#print axioms windowOfTable
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill
