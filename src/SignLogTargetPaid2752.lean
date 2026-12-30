import SignLogTarget2752
import SignStartupGuard
import SignGateTape

/-! Evaluate the physical selection on the updated tape and carry the log
invariant through paid branches. See docs/reduction/SignLogTarget2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752.Signer.Scan (Invariant Records Paying)
open Alias29.U2752.SignerLog.History (im)
open PaidSign (Piece count)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (nonce baseOf)
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
attribute [local irreducible] seed index msg stream message SaltWire.hide

def fromResult {Out : Type} (fs : Loop.History Place) (w : Fin (2^25) → BitVec 256)
    (p : Place) : Stage ⊕ Out → Decision St
  | .inl f => .retry ((p,f)::fs,w)
  | .inr _ => .issue

private theorem selected_step {Out : Type} (j : Loop.Job Place Out) (m : Message) (base : Salt)
    (h : Hash) (n : ℕ) (fs : Loop.History Place) (w : Fin (2^25) → BitVec 256)
    (a : BitVec 256) (p : Place) (r : Stage ⊕ Out)
    (here : h (msg (nonce base (2^25) n) m) = a)
    (sel : j.select fs a = some p)
    (ev : evalWithAnswerFn h (j.visit (nonce base (2^25) n) a p) = r) :
    GiveUp.lift w (Loop.step j m base (2^25) h n fs) = fromResult fs w p r := by
  rw [Loop.step, here, sel]
  simp only [ev]
  cases r <;> rfl

variable (sk : SecretKey) (m : Message)

def entry := initialState sub .sign (sk,m)

theorem loaded : Uniform2752.Loop.Loaded (entry sk m) m :=
  (Alias29.Images.StartupGuard.initial_inputs sub sk m rfl rfl layout_ok size_lt_limit).message

def paidDecision (z : MachineState) (y : Hash) (n : ℕ) (st : St) (a : BitVec 256)
    (p : Place) : Decision St :=
  let w := Function.update st.2 (Refresh.pos (2^25) n) a
  let g := overlay z y n w
  fromResult st.1 w p ((S sk m (nonce (baseOf z g) (2^25) n) a).outcome g p)

theorem selected_paid {z : MachineState} {n : ℕ} {st : St} {a : BitVec 256} {p : Place}
    {mark : Mark} (load : Uniform2752.Loop.Loaded z m) (T : Tariff) (y : Hash) (hn : n < 2^25)
    (k : ℕ) (sel : selectPhys mark st.1 a = some p) :
    (bridgePhys T mark (visit sk m) m z y).visit n k st a = paidDecision sk m z y n st a p := by
  let w := Function.update st.2 (Refresh.pos (2^25) n) a
  let g := overlay z y n w
  have here : g (msg (nonce (baseOf z g) (2^25) n) m) = a :=
    (overlay_current load y hn w).trans (Function.update_self _ _ _)
  let prog := S sk m (nonce (baseOf z g) (2^25) n) a
  exact selected_step (jobPhys mark (visit sk m)) m (baseOf z g) g n st.1 w a p
    (prog.outcome g p) here sel (prog.compose_eval g p)

variable (h : Hash) (T : Tariff) (mark : Mark) (inv : Invariant)

def Continuation : Prop :=
  let z := entry sk m
  ∀ n k st s, Live' z h mark inv (n+1) (k+1) st s →
    let i := 2^25 - (n+1)
    let a := h (SaltWire.index z h i)
    ∀ p, selectPhys mark st.1 a = some p →
      1 ≤ chargePhys T mark st.1 a ∧ Signer.Scan.HT3.Children s ∧ Signer.Scan.HT3.Table s ∧
      ∀ t, Paying s t i a p → ∀ u v j c, Steps image t j c v → j ≤ 5833 → c ≤ 6058 →
        HT2Entry z h st s u v n k a p →
        Piece image h (after' z h mark inv n k (paidDecision sk m z (SaltWire.hide z h) n st a p))
          v (chargePhys T mark st.1 a - 1)

variable {sk m h T mark inv}

theorem Continuation.paid (work : Continuation sk m h T mark inv) :
    let z := entry sk m
    PaidOnly' z h mark inv (bridgePhys T mark (visit sk m) m z (SaltWire.hide z h)) := by
  intro z
  apply HT2Only'.paidOnly
  intro n k st s live i a p sel
  have load : Uniform2752.Loop.Loaded z m := TargetStages.loaded sk m
  rw [selected_paid sk m (n := n) (st := st) load T (SaltWire.hide z h) live.1.fuel.2 k sel]
  exact work n k st s live p sel

theorem Continuation.paths (work : Continuation sk m h T mark inv)
    (record : Records inv) (fee : T.skip = 1)
    (front : Piece image h (Live' (entry sk m) h mark inv (2^25) 26 ([],fun _ => 0))
      (entry sk m) T.setup) :
    LocalPaths' (entry sk m) h m T mark (visit sk m) :=
  ⟨inv,front,work.paid.marked record (TargetStages.loaded sk m) fee⟩

theorem Continuation.bound (work : Continuation sk m h T mark inv)
    (record : Records inv) (fee : T.skip = 1)
    (front : Piece image h (Live' (entry sk m) h mark inv (2^25) 26 ([],fun _ => 0))
      (entry sk m) T.setup) (fuel : ℕ) :
    let z := entry sk m
    (evalWithAnswerFn h (Riscv.execute image fuel z)).compressions ≤
      count z h (2^25) 26 (bridgePhys T mark (visit sk m) m z (SaltWire.hide z h)) :=
  (work.paths record fee front).bound (TargetStages.loaded sk m) fee fuel

end
end Alias29.U2752.SignerLog.Scan.TargetStages
