import SignLogCapOrders2752
import SignLogStageLocations2752
import SignLogMarkGate2752
import Alias29Query

/-! See docs/reduction/SignLogCapActive2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base (hashInput_eq_mkQuery)
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.GiveUp.DirectRows (eligible)
open Uniform2752.GiveUp.Phys.LogCapPrefix (CapRowInput ReadyCap remFuel)
open LogRows (header)
open LogRows.Orders (CapReached)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {D : Finset Query}

theorem packet_mem (cover : Covers D) (l b c : ℕ) (x : LogRows.Payload) :
    OfferClass.packet l b c x ∈ D := by
  let w := OfferClass.words l b c x
  let s := (initialMachine.setReg .x11 64).writeWords 0
    [w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7]
  have eq : hashInput s = OfferClass.packet l b c x := by
    refine hashInput_eq_mkQuery s 0 1 (by decide) w rfl rfl (by decide) (by decide) ?_
    intro j hj
    interval_cases j <;> rfl
  exact eq ▸ cover s

variable (sk : SecretKey) (m : Message) (mark : Digest.Mark)

def CapSearch (cover : Covers D) : Prop :=
  ∀ (i j : ℕ) (fs : Loop.History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    SignLogCapPotential.Active i j →
    ReadyCap (initialState sub .sign (sk,m)) mark (visit sk m)
      (fun z => evalWithAnswerFn (extend D ∅ z.1) (markedLost sk mark) = false) i j fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ k : Fin 4, eligible fs p k → ∀ w : D → Ans,
      CapReached (header (p := p) (i := k) (packet_mem cover _ _ _)) (initialState sub .sign (sk,m))
        (S sk m) (remFuel i) x a
        (Refresh.paint (lockedRun (initialState sub .sign (sk,m)) (LogRows.C (initialState sub .sign (sk,m)) D)
          (footPhys (LogRows.C (initialState sub .sign (sk,m)) D) (LogRows.R D)) fs) x.1 w)

def cap_input (cover : Covers D) (work : CapSearch sk m mark cover) :
    CapRowInput (initialState sub .sign (sk,m)) mark (visit sk m) (S sk m) (markedLost sk mark)
      (LogRows.C (initialState sub .sign (sk,m)) D) (LogRows.R D) where
  replay := logReplay sk m (initialState sub .sign (sk,m)) cover
  apart := LogRows.regionsApart D
  common := LogRows.common (initialState sub .sign (sk,m))
  seedOff := LogRows.noSeedR (initialState sub .sign (sk,m))
  first i j fs x live ready a p sel k active w :=
    (work i j fs x live ready a p sel k active w).pass (logReplay sk m (initialState sub .sign (sk,m)) cover)

end
#print axioms packet_mem

end Alias29.U2752.SignerLog.Scan.TargetStages
