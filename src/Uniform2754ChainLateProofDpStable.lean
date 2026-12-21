import Uniform2754ChainLateProofDpChild
import Uniform2754ChainLateProofDpCrowdStay
import Uniform2754ChainLateProofDpTurns
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

def stableAt (t : ℕ) (P : Ticket → Prop) :=
  ∀ x y, P x → pathPrefix k x t y → P y

theorem stable_prefix {t u : ℕ} (h : u ≤ t) (x : Ticket) :
    stableAt k t (pathPrefix k x u) :=
  fun _ _ a b i m => (b i (m.trans h)).trans (a i m)

theorem stable_inactive {t u : ℕ} (h : u ≤ t) (x y : Ticket) :
    stableAt k t (inactive k x y u) := by
  unfold inactive
  split
  · intro v w a b
    unfold offOwner
    rw [b 0 (Nat.zero_le _)]
    exact a
  · exact stable_prefix k h _

theorem stable_turn {t : ℕ} {P : Ticket → Prop} (h : stableAt k t P) (c : Bool) :
    stableAt k (t+1) (fixedTurn P t c) := by
  intro x y a b
  exact ⟨h x y a.1 (fun i m => b i (by omega)),
    (consecutive_turn k x y t (b t (by omega)) (b _ le_rfl)).trans a.2⟩

theorem child_sub (t : ℕ) (b : Node n j) (g : Transition n) (d : Sample n j)
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (target : stableAt k (t+1) X) (lanes : ∀ i, stableAt k (t+1) (Y i))
    (fixed : ∀ i ∉ revealed b g, Y i = b.cell.lane i) (m : inside X Y d.1 d.2.1)
    (x : Ticket) (y : Bucket n)
    (h : inside (child k t b g d).cell.target (child k t b g d).cell.lane x y) :
    inside X Y x y := by
  refine ⟨target _ _ m.1 h.1,?_⟩
  intro i
  have hi := h.2 i
  by_cases r : i ∈ revealed b g
  · simp only [child,if_pos r] at hi
    exact lanes i _ _ (m.2 i) hi
  · simp only [child,if_neg r] at hi
    rw [fixed i r]
    exact hi

#print axioms stable_turn
#print axioms child_sub
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
