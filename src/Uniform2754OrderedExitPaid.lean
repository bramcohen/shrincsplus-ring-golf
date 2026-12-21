import Uniform2754OrderedExitCoin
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

theorem paidByExit (h : B≤44) (F : Fin n → ℚ)
    (low : ∀ i,0 ≤ F i) (off : ∀ i∉T,((S i).card:ℚ)≤F i)
    (i : ↥T) (hg : G ≤ 8) (hd : d ≤ G) (on : (orient T K i).live=true)
    (run : ∀ x ∈ selectedSeeds (goal B t) S T K i, trace G d (play x) (goal B t))
    (u : ∀ i : ↥T,∃ W : Bool → ℚ,
      Flex.Input play (goal B t) (selectedSeeds (goal B t) S T K i) (orient T K i) W ∧
      W (!(orient T K i).live)≤F i.val) :
    avg (fun R => renewCount B S T K (switchRanks T v R) t) ≤ (∏ j,F j)*portion i G d (orient T K) := by
  choose W input cap using u
  refine (exitMean (v:=v) h input i hg hd on run).trans ?_
  rw [←mul_assoc,Nat.cast_prod]
  have n1 : 0 ≤ ∏ j,W j (!(orient T K j).live) := prod_nonneg fun i _ => (input i).low _
  apply mul_le_mul_of_nonneg_right _ (portionNN _ _ _ _)
  rw [←outsideFactor T F]
  exact mul_le_mul (prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
    off i.val (mem_compl.mp i.property))) (prod_le_prod (fun i _ => (input i).low _)
    (fun i _ => cap i)) n1 (prod_nonneg fun i _ => low i.val)
#print axioms paidByExit
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
