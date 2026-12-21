import Uniform2754ChainLateProofDpBankBuild
import Alias29Alphabet
open _root_.Alias29.Alphabet
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 50000
def distinctRankWords (a n : ℕ) := ((List.range n).map (word a)).dedup.length
theorem top_rank_words : distinctRankWords top 255 = 134 := by decide +kernel
#print axioms top_rank_words
theorem second_rank_words : distinctRankWords second 255 = 180 := by decide +kernel
#print axioms second_rank_words
theorem middle_rank_words : distinctRankWords middle 1445 = 375 := by decide +kernel
#print axioms middle_rank_words
theorem last_rank_words : distinctRankWords last 2025 = 315 := by decide +kernel
#print axioms last_rank_words
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
