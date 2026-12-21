import Uniform2754OrderedExitPost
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


open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping
variable {G d : ℕ}

theorem exitCharge (h : B≤44) {W : ↥T → Bool → ℚ}
    (u : ∀ j,Flex.Input play (goal B t) (selectedSeeds (goal B t) S T K j) (orient T K j) (W j))
    (i : ↥T) (hg : G ≤ 8) (hd : d ≤ G) (on : (orient T K i).live=true)
    (run : ∀ x ∈ selectedSeeds (goal B t) S T K i, trace G d (play x) (goal B t))
    (R : Paired.Ranks ↥T) :
    renewCount B S T K (switchRanks T v R) t ≤
      ((∏ i : ↥(Tᶜ),(S i.val).card):ℕ) *
        selectedPay (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping.pick i G d) true (Post.forced W (orient T K)) (orient T K) R := by
  let v' := switchRanks T v R
  obtain ⟨A,m,k⟩ := Post.restrictedBill (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping.pick i G d) u (ordinaryRanks v' T)
    (selected_exit i hg hd on run)
  have e := Post.restrictedTable (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping.pick i G d) (fun j => (u j).low) m
  simp only [v',selectedPay,sizeSame] at e
  refine le_trans (b := ((∏ i : ↥(Tᶜ),(S i.val).card):ℕ) * ∑ r∈A,Flex.pay W (tag8 r)) ?_
    (mul_le_mul_of_nonneg_left e (by positivity))
  change renewCount B S T K v' t ≤ _
  unfold renewCount
  rw [tune (Fintype.piFinset S) (terminalTrial B T K v' t)]
  exact separate (T:=T) (fun b => (localTrials S B T K v' t b).card)
    (fun b => (Post.space play (goal B t) (selectedSeeds (goal B t) S T K) (ordinaryRanks v' T) b).card)
    _ _ (fun _ => localBound h) k

theorem exitMean (h : B≤44) {W : ↥T → Bool → ℚ}
    (u : ∀ j,Flex.Input play (goal B t) (selectedSeeds (goal B t) S T K j) (orient T K j) (W j))
    (i : ↥T) (hg : G ≤ 8) (hd : d ≤ G) (on : (orient T K i).live=true)
    (run : ∀ x ∈ selectedSeeds (goal B t) S T K i, trace G d (play x) (goal B t)) :
    avg (fun R => renewCount B S T K (switchRanks T v R) t) ≤
      ((∏ i : ↥(Tᶜ),(S i.val).card):ℕ) *
        ((∏ j, W j (!(orient T K j).live)) * portion i G d (orient T K)) := by
  rw [←portionFactor,←avgTimes]
  exact avgMono (fun R => exitCharge h u i hg hd on run R)
#print axioms exitMean
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
