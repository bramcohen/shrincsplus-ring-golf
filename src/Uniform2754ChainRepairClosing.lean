import Uniform2754ChainRepairWindowed
import Uniform2754ChainRepairAverage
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
def orient (T K : Finset (Fin n)) : ↥T → Status :=
  fun i => if i.val∈K then .centered else .pending

def renewCount (B : ℕ) (S : Fin n → Finset Seed) (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape) :=
  avg (fun b : Bonus n => ∑ x ∈ Fintype.piFinset S, Masks.ind
      (terminalTrial B T K v t b.1 x b.2))

theorem closing {S : Fin n → Finset Seed} {T K : Finset (Fin n)} {v : DrawRanks n} {t : Tape}
    (h : B≤44) {W : ↥T → Bool → ℚ}
    (u : ∀ j,Flex.Input play (goal B t) (selectedSeeds (goal B t) S T K j) (orient T K j) (W j)) :
    ∃ A : Finset (Reentry.Partial.Whole ↥T), (∀ r∈A,Post.full (goal B t) (ordinaryRanks v T) (orient T K) r) ∧
    renewCount B S T K v t ≤ ((∏ i : ↥(Tᶜ),(S i.val).card):ℕ) * ∑ r∈A,Flex.pay W (tag8 r) := by
  obtain ⟨A,m,k⟩ := Post.allBill u (ordinaryRanks v T)
  refine ⟨A,m,?_⟩
  unfold renewCount
  rw [tune (Fintype.piFinset S) (terminalTrial B T K v t)]
  exact separate (T:=T) (fun b => (localTrials S B T K v t b).card)
    (fun b => (Post.space play (goal B t) (selectedSeeds (goal B t) S T K) (ordinaryRanks v T) b).card)
    _ _ (fun _ => localBound h) k
#print axioms closing
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

