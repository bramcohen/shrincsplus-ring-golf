import Uniform2754OrderedGapDelayedBins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


variable {α : Type} (S : Finset α) (B : α → Team) {P : Policy}

def roll (n u a : ℕ) (v : ℕ → ℕ) (d : ℕ) :=
  Replay.update (delayedBins S B Team.left n u a d + delayedBins S B Team.right n u a d +
    carried n v d) (skipBins S B n u a d)

def teamRows (n : ℕ) (v : ℕ → ℕ) : Bill := fun F D =>
  (∑ j ∈ S, (B j).input F D) + reserve n v F D

theorem run_reserve (T : Finset Paired.Window) (t : Paired.Window → ℕ → ℕ)
    (hu : Width u) (ha : a < 11) (hn : n ≤ 73)
    (hl : feasible S B Team.left n) (hr : feasible S B Team.right n)
    (h : ∀ j ∈ S, (B j).Valid n u a P)
    (routing : Routing n (cells S (fun j => (B j).cutoff)) (fun j => (B j.1).row)
      (fun j => (B j.1).sent n u a) (fun j => j.2) T t) :
    Step n u a P (teamRows S B n v) (fun F D =>
      (∑ q ∈ T, arrival q (t q) F) + reserve n (roll S B n u a v) F D) := by
  intro F D dn dm cap
  refine le_trans (add_le_add (Team.run S B T t h routing F D dn dm cap)
    (carried_bound n v D dn (dispatch n u a P F D))) ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  simp only [Team.deferred,sum_add_distrib,skip_bins]
  rw [add_assoc,add_comm (chargeBins n 231 _ D)]
  refine le_trans (add_le_add (add_le_add (add_le_add
    (delayed_bins S B Team.left hu ha hn hl F D dn)
    (delayed_bins S B Team.right hu ha hn hr F D dn)) le_rfl) le_rfl) ?_
  rw [bins_add,bins_add]
  exact next_reserve n _ _ F D dn

#print axioms run_reserve

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
