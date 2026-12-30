import SignLogMarkedRows2752
import SignLogOrderReached2752

/-! See docs/reduction/SignLogMarkedOrders2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.GiveUp.DirectRows (eligible)
open LogRows (header)
open LogRows.Orders (ReachedOrder priced_of_reached)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

variable (sk : SecretKey) (m : Message) (mark : Digest.Mark)

def MarkedOrders (D : Finset Query) (one : ∀ q : Query, q.1 = 0 → q ∈ D) : Prop :=
  ∀ (n k : ℕ) (fs : Loop.History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyPhys (tailEntry sk m) mark (visit sk m)
      (fun x => evalWithAnswerFn (extend D ∅ x.1) (markedLost sk mark) = false)
      (n+1) (k+1) fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ i : Fin 4, eligible fs p i → ∀ w : D → Ans,
      ReachedOrder (header (p := p) (i := i) (fun _ => one _ rfl)) (tailEntry sk m)
        (S sk m) n x a
        (Refresh.paint (lockedRun (tailEntry sk m) (LogRows.C (tailEntry sk m) D)
          (footPhys (LogRows.C (tailEntry sk m) D) (LogRows.R D)) fs) x.1 w)

theorem markedSearch_of_orders {D : Finset Query} (cover : Covers D)
    {one : ∀ q : Query, q.1 = 0 → q ∈ D} (work : MarkedOrders sk m mark D one) :
    MarkedSearch sk m mark D one :=
  fun n k fs x ready a p sel i active w =>
    priced_of_reached (work n k fs x ready a p sel i active w)
      (logReplay sk m (tailEntry sk m) cover)

theorem markedRows_of_orders
    (work : ∀ D, Covers D → ∀ one, MarkedOrders sk m mark D one) :
    HasRows sk m mark :=
  markedRows sk m mark fun D cover one =>
    markedSearch_of_orders sk m mark cover (work D cover one)

end
end Alias29.U2752.SignerLog.Scan.TargetStages
