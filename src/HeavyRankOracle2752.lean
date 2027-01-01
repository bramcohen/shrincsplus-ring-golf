import HeavyRankCost2752
import Uniform2754IncompleteD1RankOracle

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LastRank
open LoadFamily
open _root_.Uniform2754.SideEval.Wide.RankColumn

theorem count_block {b : ℕ} (hb : 8 ≤ b) (fail : ℕ) (ms : List ℕ) :
    rankCount b fail ms = rankCount 8 fail ms := by
  have w : wordCount b = wordCount 8 := by
    simp [wordCount,show ¬ b < 8 by omega,show ¬ b < 2 by omega]
  have a : alphabet b = alphabet 8 := by
    simp [alphabet,show ¬ b < 8 by omega,show b ≠ 0 by omega,show b ≠ 1 by omega]
  simp only [rankCount,below,choices,w,a]

def amount (fail : ℕ) (ms : List ℕ) : ℕ :=
  if ms.isEmpty then unit else
  ceilDiv ((count fail ms).toNat * unit) (wordCount 8 ^ (ms.length+1))

theorem amount_eq {t : ℕ} (ht : 32 ≤ t) (last : Bool) (ms : List ℕ) :
    amount (if last then 2^(t%4) else 0) ms = rankPrice t last ms := by
  have w : wordCount (t/4) = wordCount 8 := by
    simp [wordCount,show ¬ t/4 < 8 by omega,show ¬ t/4 < 2 by omega]
  simp only [amount,rankPrice,count_eq,count_block (b:=t/4) (by omega),w]

def oracle (t : ℕ) (last : Bool) (ms : List ℕ) :=
  if t < 32 then rankOracle t last ms else amount (if last then 2^(t%4) else 0) ms.mergeSort

theorem oracle_eq : oracle = rankPrice := by
  funext t last ms
  rw [oracle]
  split
  · rw [rankOracleEq]
  · rw [amount_eq (t:=t) (by omega),rankSorted]

#print axioms count_block
#print axioms amount_eq
#print axioms oracle_eq
end LastRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
