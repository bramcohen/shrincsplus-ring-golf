import SignLogCapPrefix2752
import SignLogIndexedScan2752

/-! One fixed-hash driver step at the machine's upward index.
See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.SignRetry
open Alias29.Contest.SaltWire (Salt)
open Uniform2752 Uniform2752.GiveUp.Phys.LogCapPrefix
open Uniform2752.GiveUp.Phys (selectPhys jobPhys)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open SignLogCapPotential (runCap)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.message SaltWire.seed msg

abbrev VisitProgram := Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Unit)

def saltAt (entry : MachineState) (h : Hash) (i : ℕ) :=
  Loop.nonce (Loop.baseOf entry h) (2^25) (remFuel i)

def answer (entry : MachineState) (h : Hash) (i : ℕ) := h (SaltWire.index entry h i)

def Issues (entry : MachineState) (h : Hash) (m : Message) (mark : Mark)
    (V : VisitProgram) (n i j : ℕ) (fs : History Place) : Prop :=
  runCap (capDriver (jobPhys mark V) m entry) n i j fs h = false

variable {entry : MachineState} {h : Hash} {m : Message} {mark : Mark} {V : VisitProgram}
    {n i j : ℕ} {fs : History Place}

theorem Issues.active (ok : Issues entry h m mark V n i j fs) : Active i j := by
  by_contra off
  have dead : ¬ SignLogCapPotential.Active i j := off
  unfold Issues at ok
  cases n <;> rw [runCap,if_neg dead] at ok <;> contradiction

theorem Issues.next (ok : Issues entry h m mark V (n+1) i j fs) (loaded : Loop.Loaded entry m) :
    match selectPhys mark fs (answer entry h i) with
    | none => Issues entry h m mark V n (i+1) j fs
    | some p =>
      match evalWithAnswerFn h (V (saltAt entry h i) (answer entry h i) p) with
      | .inl f => Issues entry h m mark V n (i+1) (j+1) ((p,f)::fs)
      | .inr _ => True := by
  have act : SignLogCapPotential.Active i j := ok.active
  have hi := active_i_lt act
  let d := capDriver (jobPhys mark V) m entry
  change runCap d (n+1) i j fs h = false at ok
  rw [runCap,if_pos act] at ok
  have eq : d i j fs h =
      match selectPhys mark fs (answer entry h i) with
      | none => Decision.skip fs
      | some p =>
        match evalWithAnswerFn h (V (saltAt entry h i) (answer entry h i) p) with
        | .inl f => Decision.retry ((p,f)::fs)
        | .inr _ => Decision.issue := by
    change Loop.step (jobPhys mark V) m (Loop.baseOf entry h) (2^25) h (remFuel i) fs = _
    rw [Loop.step,Loop.nonce_index loaded (by decide) h _ (remFuel_lt hi),
      show 2^25 - (remFuel i + 1) = i by rw [remFuel_add_one hi]; omega]
    simp only [jobPhys,answer,saltAt]
    cases selectPhys mark fs (h (SaltWire.index entry h i)) with
    | none => rfl
    | some p =>
      dsimp only
      cases evalWithAnswerFn h (V (Loop.nonce (Loop.baseOf entry h) (2^25) (remFuel i))
        (h (SaltWire.index entry h i)) p) <;> rfl
  rw [eq] at ok
  cases e : selectPhys mark fs (answer entry h i) with
  | none => rw [e] at ok; exact ok
  | some p =>
    rw [e] at ok
    dsimp only at ok ⊢
    cases ev : evalWithAnswerFn h (V (saltAt entry h i) (answer entry h i) p) with
    | inl f => rw [ev] at ok; exact ok
    | inr => trivial

#print axioms Issues.active
#print axioms Issues.next
end
end Alias29.U2752.LogCap
