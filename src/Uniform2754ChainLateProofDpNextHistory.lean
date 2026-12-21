import Uniform2754ChainLateProofDpPrefixWords
import Uniform2754ChainLateProofDpOutput
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp


def nextHistory (j t : ℕ) (coarse : Bool) (h : Hist) (A : ℕ → Finset (Fin n))
    (M V : Finset (Fin n)) (o : Output) : Hist :=
  let B := fun u => if u = t then M else A u
  ⟨o.live,o.pending,o.count,o.flags,liveList B ((t+1)/4) (t+1) V,
    deadList B ((t+1)/4) (t+1) V,resetBucket j t coarse h⟩

theorem history_of_output {t : ℕ} {coarse : Bool} {h : Hist}
    {A : ℕ → Finset (Fin n)} {M V : Finset (Fin n)} {o : Output}
    (past : ∀ u < t, A u = eligibility k x y a u)
    (today : M = eligibility k x y a t) (live : V = retained k x y a (t+1))
    (prev : h = stateAt coarse k x y a t) (outcome : o = outputAt coarse k x y a t) :
    nextHistory j t coarse h A M V o = stateAt coarse k x y a (t+1) := by
  have eq : ∀ u < t+1, (if u = t then M else A u) = eligibility k x y a u := by
    intro u hu
    split
    next e => subst u; exact today
    next => exact past u (by omega)
  obtain ⟨l,d⟩ := prefix_lists (A:=fun u => if u = t then M else A u) eq ((t+1)/4) V
  unfold nextHistory
  dsimp only
  rw [l,d,live,prev,outcome,←state_bucket]
  rfl

#print axioms history_of_output
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
