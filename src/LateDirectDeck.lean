import LateDirectFresh
import Uniform2754ChainPrefixProofMatRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open _root_.Alias29
noncomputable section
set_option maxHeartbeats 1800000

/-- Changing the width after block one leaves the channel coefficients unchanged. -/
theorem matrix_eq_sixteen {b : ℕ} (u : ℕ) (hb : 2 ≤ b) :
    matrix u b = matrix 16 b := by
  have start : PairLite.starts u b = PairLite.starts 16 b := LateDirect.starts_eq u 16 hb
  have term : PairLite.calcTerm u b = PairLite.calcTerm 16 b := by
    funext k n v R m x y z w
    simp only [PairLite.calcTerm, start]
  have gather : PairLite.gathered u b = PairLite.gathered 16 b := by
    funext n v R T L m d
    have f : PairLite.freeAt u b 0 n v R m = PairLite.freeAt 16 b 0 n v R m := by
      simp only [PairLite.freeAt, term]
    have s : PairLite.summed u b n v R T L m d = PairLite.summed 16 b n v R T L m d := by
      simp only [PairLite.summed, term]
    unfold PairLite.gathered
    rw [f, s]
  have quote : quoted u b = quoted 16 b := by
    funext n R T L i a c r out tag
    simp only [quoted, gather]
  funext e l R T L i out tag
  simp only [matrix, quote]

theorem agrees_of_sixteen {b n : ℕ} (u : ℕ) (hb : 2 ≤ b) {A : Deck}
    (ok : Agrees A n 16 b) : Agrees A n u b := by
  intro e l h i o t
  rw [ok e l h i o t]
  simp only [slab, radixFor, matrix_eq_sixteen u hb]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
