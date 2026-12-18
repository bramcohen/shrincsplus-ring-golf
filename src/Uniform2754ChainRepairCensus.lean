import Uniform2754ChainRepairClosing
import Uniform2754ChainRepairForced
import Uniform2754ChainRepairWeave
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
open Paired
variable {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed} {t : Tape}

def singlePay (S : Fin n → Finset Seed) (T K : Finset (Fin n)) (W : ↥T → Bool → ℚ) :=
  ((∏ i : ↥(Tᶜ),(S i.val).card):ℕ) *
    (((∏ j∈Flex.centers (orient T K),W j false) * (∏ j∈Flex.others (orient T K),W j true)) *
      table8 (Flex.centers (orient T K)).card (Flex.others (orient T K)).card)

theorem endCharge (h : B≤44) {W : ↥T → Bool → ℚ}
    (u : ∀ j,Flex.Input play (goal B t) (selectedSeeds (goal B t) S T K j) (orient T K j) (W j))
    (R : Paired.Ranks ↥T) :
    renewCount B S T K (switchRanks T v R) t ≤
      ((∏ i : ↥(Tᶜ),(S i.val).card):ℕ) * sumPay (Post.forced W (orient T K)) (orient T K) R := by
  obtain ⟨A,m,k⟩ := closing (v:=switchRanks T v R) h u
  have e := Post.table (fun j => (u j).low) m
  simp only [sumPay,sizeSame] at e
  exact k.trans (mul_le_mul_of_nonneg_left e (by positivity))

theorem forcedMean (h : B≤44) {W : ↥T → Bool → ℚ}
    (u : ∀ j,Flex.Input play (goal B t) (selectedSeeds (goal B t) S T K j) (orient T K j) (W j)) :
    avg (fun R => renewCount B S T K (switchRanks T v R) t) ≤ singlePay S T K W := by
  refine (avgMono fun R => endCharge (v:=v) h u R).trans ?_
  rw [singlePay,←Post.total,meanPay]
  simp only [avg,←mul_sum,mul_div_assoc]
  exact le_rfl
#print axioms forcedMean
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

