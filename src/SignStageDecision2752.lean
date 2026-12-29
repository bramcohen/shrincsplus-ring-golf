import SignAddressStages2752
import SignGateTape

/-! Evaluate the selected branch of the paid loop on its updated tape.
See docs/reduction/SignAddressStages2752.md. -/
namespace Uniform2752.SignRows.AddressStages
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (nonce baseOf Loaded)
open Uniform2752.GiveUp
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
attribute [local irreducible] seed index msg stream message

variable {O Out : Type} (P : AddressStages O Out)

def Stops (S : Stages O Out) (h : Hash) (p : Place) : Stage → Prop
  | .third => (S.r3 h p).2.1 = false
  | .second => (S.r3 h p).2.1 = true ∧ (S.r2 h p).2.1 = false
  | .first => (S.r3 h p).2.1 = true ∧ (S.r2 h p).2.1 = true ∧ (S.r1 h p).2.1 = false
  | .owner => (S.r3 h p).2.1 = true ∧ (S.r2 h p).2.1 = true ∧
      (S.r1 h p).2.1 = true ∧ (S.r0 h p).2 = none

theorem stop_outcome {S : Stages O Out} {h : Hash} {p : Place} {f : Stage}
    (e : Stops S h p f) : S.outcome h p = Sum.inl f := by
  cases f with
  | third => simp [Stages.outcome, show (S.r3 h p).2.1 = false from e]
  | second =>
    obtain ⟨a,b⟩ := e
    simp [Stages.outcome, a, b]
  | first =>
    obtain ⟨a,b,c⟩ := e
    simp [Stages.outcome, a, b, c]
  | owner =>
    obtain ⟨a,b,c,d⟩ := e
    simp [Stages.outcome, a, b, c, d]

def tape (z : MachineState) (y : Hash) (n : ℕ) (st : St) (a : BitVec 256) : Hash :=
  overlay z y n (Function.update st.2 (Refresh.pos (2^25) n) a)

def current (z : MachineState) (h : Hash) (n : ℕ) (a : BitVec 256) : Stages O Out :=
  P.S (nonce (baseOf z h) (2^25) n) a

variable {z : MachineState} {m : Message} {n : ℕ} {p : Place}
  {mark : Digest.Mark} {st : St} {a : BitVec 256}

def fromResult (fs : Loop.History Place) (w : Fin (2^25) → BitVec 256)
    (p : Place) : Stage ⊕ Out → Decision St
  | .inl f => .retry ((p,f)::fs,w)
  | .inr _ => .issue

private theorem selected_step (j : Loop.Job Place Out) (m : Message) (base : Salt)
    (h : Hash) (n : ℕ) (fs : Loop.History Place) (w : Fin (2^25) → BitVec 256)
    (a : BitVec 256) (p : Place) (r : Stage ⊕ Out)
    (here : h (msg (nonce base (2^25) n) m) = a)
    (sel : j.select fs a = some p)
    (ev : evalWithAnswerFn h (j.visit (nonce base (2^25) n) a p) = r) :
    GiveUp.lift w (Loop.step j m base (2^25) h n fs) = fromResult fs w p r := by
  rw [Loop.step, here, sel]
  simp only [ev]
  cases r <;> rfl

theorem selected (loaded : Loaded z m) (T : Tariff) (y : Hash) (hn : n < 2^25)
    (k : ℕ) (sel : Digest.select mark st.1 a = some p) :
    let h := tape z y n st a
    (bridge2 T mark P.visit m z y).visit n k st a =
      fromResult st.1 (Function.update st.2 (Refresh.pos (2^25) n) a) p
        ((P.current z h n a).outcome h p) := by
  let w := Function.update st.2 (Refresh.pos (2^25) n) a
  let h := overlay z y n w
  have here : h (msg (nonce (baseOf z h) (2^25) n) m) = a :=
    (overlay_current loaded y hn w).trans (Function.update_self _ _ _)
  exact selected_step (job mark P.visit) m (baseOf z h) h n st.1 w a p
    ((P.current z h n a).outcome h p) here sel ((P.current z h n a).compose_eval h p)

theorem retry (loaded : Loaded z m) (T : Tariff) (y : Hash) (hn : n < 2^25)
    (k : ℕ) (sel : Digest.select mark st.1 a = some p) (f : Stage)
    (e : let h := tape z y n st a
         Stops (P.current z h n a) h p f) :
    (bridge2 T mark P.visit m z y).visit n k st a =
      .retry ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a) := by
  rw [P.selected loaded T y hn k sel, stop_outcome e]

end
end Uniform2752.SignRows.AddressStages
