import SignGiveUpCover2752
import SignGateTape
import SignLogHistory2752

/-!
The paid loop with the redesign's selection. Main's `bridge2` (`Uniform2752PaidBridge`) runs
`Loop.step` with `job`, which selects by `Digest.select`, and charges by `Tariff.charge`, also on
`Digest.select`. The redesign image selects by `select'` (`SignLogHistory2752`), so its loop model
is this one.

* `select'_eq`: `SignerLog.History.select' = selectPhys`.
* `chargePhys`, `bridgePhys`: `Tariff.charge` and `bridge2` with `selectPhys` and `jobPhys`.
* `bridgePhys_skip`: main's `bridge_skip` for `bridgePhys`. A `selectPhys`-miss keeps the history,
  records the answer on the tape and pays the skip fee.
-/
set_option autoImplicit false

namespace Uniform2752.GiveUp
namespace Phys
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped Classical
noncomputable section
attribute [local irreducible] footprint seed message index stream msg

theorem select'_eq : Alias29.U2752.SignerLog.History.select' = selectPhys := rfl

/-- `Tariff.charge` with the redesign's selection. -/
def chargePhys (T : Tariff) (mark : Digest.Mark) (fs : History Digest.Place) (b : BitVec 256) :
    Nat :=
  match selectPhys mark fs b with
  | none => T.skip
  | some p => T.fee p b

variable {Out : Type} {s : MachineState} {m : Message} {n : ℕ}

/-- `bridge2` with the redesign's selection. -/
def bridgePhys (T : Tariff) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (m : Message) (s : MachineState) (y : Hash) : PaidLoop St (BitVec 256) where
  visit n _ st b :=
    lift (Function.update st.2 (Refresh.pos (2^25) n) b)
      (Uniform2752.Loop.step (jobPhys mark visit) m
        (baseOf s (overlay s y n (Function.update st.2 (Refresh.pos (2^25) n) b))) (2^25)
        (overlay s y n (Function.update st.2 (Refresh.pos (2^25) n) b)) n st.1)
  charge _ _ st b := chargePhys T mark st.1 b
  start := ([], fun _ => 0)
  setup := T.setup

/-- **`bridge_skip` for the redesign's selection.** -/
theorem bridgePhys_skip (loaded : Loaded s m) (T : Tariff) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (y : Hash) (hn : n < 2^25) (k : Nat) (st : St) (a : BitVec 256)
    (miss : selectPhys mark st.1 a = none) :
    let p := bridgePhys T mark visit m s y
    p.charge n k st a = T.skip ∧
    p.visit n k st a = .skip (st.1, Function.update st.2 (Refresh.pos (2^25) n) a) := by
  let w := Function.update st.2 (Refresh.pos (2^25) n) a
  let h := overlay s y n w
  have here : h (msg (nonce (baseOf s h) (2^25) n) m) = a :=
    (overlay_current loaded y hn w).trans (Function.update_self _ _ _)
  have next : Uniform2752.Loop.step (jobPhys mark visit) m (baseOf s h) (2^25) h n st.1 =
      .skip st.1 := by
    have miss' : (jobPhys mark visit).select st.1 (h (msg (nonce (baseOf s h) (2^25) n) m)) =
        none := by rw [here]; exact miss
    rw [Uniform2752.Loop.step, miss']
  refine ⟨?_, congrArg (lift w) next⟩
  change chargePhys T mark st.1 a = T.skip
  rw [chargePhys, miss]

#print axioms select'_eq
#print axioms bridgePhys_skip

end
end Phys
end Uniform2752.GiveUp
