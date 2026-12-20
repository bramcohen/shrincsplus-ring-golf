import Uniform2754HighSourceOrderedEventOrdSourceBlend
import Uniform2754HighSourceOrderedEventOrdSourceFull
import Uniform2754HighSourceOrderedEventOrdMarkerBook
import Uniform2754HighSourceOrderedEventOrdMaskCalcAdd

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem mean_complementary {α : Type} [Fintype α]
    (k : Fin 3) (a : ℕ) (p : Phase) (fee : Fin 4 → ℚ)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (v : ℕ → ℚ) (hv : ∀ i ≤ 16, 0 ≤ v i)
    (rs : List (RankRow α)) (hr : ∀ r ∈ rs, normalizedRow r) :
    Complementary (fun x n => meanTable k a p (safe p x) fee v n rs) := by
  have he : ∀ x n, maskTable k a p (safe p x) fee v n =
      fun xs => refFold k a p xs (fullPay p (safe p x) fee v n) := by
    intro x n
    funext xs
    rw [table_eq]
  simp_rw [← mix_table,he]
  refine blend (mix rs) (mix_add rs) (fun h => mix_increasing rs hr _ _ h)
    (fun xs x n => refFold k a p xs (fullPay p (safe p x) fee v n)) ?_
  intro xs
  exact blend (refFold k a p xs) (fold_add k a p xs) (fun h => fold_mono k a p xs h)
    (fun l x n => fullPay p (safe p x) fee v n l) (full_complementary p fee hf v hv)

#print axioms mean_complementary
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
