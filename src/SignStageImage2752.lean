import SignStageDecision2752
import SignLoadedVisits

/-! Connect a selected visit on the updated tape to the submitted image at the pair cut.
See docs/reduction/SignAddressStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2752.SignRows (AddressStages)
open Attached (Layer)
open Attached.Route (Ring Retry)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price menuPrice

variable {O Out : Type} (P : AddressStages O Out) (T : Tariff)
  (z : MachineState) (h : Hash) (mark : Mark) (m : Message)

/-- Image obligations at a paid entry. A continuing lower miss only needs
the flags through the missed layer. The owner starts at the pair cut. -/
def StageTasks : Prop :=
  let model := bridge2 T mark P.visit m z (SaltWire.hide z h)
  ∀ n b st old, Live z h mark (inv z h mark) (n+1) (b+1) st old →
    let i := 2^25 - (n+1)
    let a := h (SaltWire.index z h i)
    let tape := AddressStages.tape z (SaltWire.hide z h) n st a
    let limit := model.charge n b st a - 1
    let post := after z h mark (inv z h mark) n b (model.visit n b st a)
    ∀ p, Digest.select mark st.1 a = some p →
    ∃ seek : Layer → Nat, 1 + lowerPrice seek ≤ model.charge n b st a ∧
      ∀ s tree, Paying old s i a p → Data z tree old mark →
        Searches h z tree old mark p n b seek ∧
        (∀ t j, j ≤ lowerPrice seek → Path h s t j →
          (∀ l, Retry z h mark (memory z mark) n b st p l t →
            AddressStages.Stops (P.current z tape n a) tape p (Attached.stage l)) ∧
          (∀ d, AttachedEntry z h old d n b a p → Ring region old d p n b t →
            j + OwnerLoop.seekPrice p + 99 ≤ limit)) ∧
        OwnerLoop.PairFinish h z tree old s mark p n b st a post limit

variable {P T z h mark m}

theorem StageTasks.pair (work : StageTasks P T z h mark m) (loaded : Loop.Loaded z m) :
    SearchTasks .pair z h mark (bridge2 T mark P.visit m z (SaltWire.hide z h)) := by
  intro n b st old live i a limit post p sel
  obtain ⟨seek,price,run⟩ := work n b st old live p sel
  refine ⟨seek,price,?_⟩
  intro s tree pay data
  obtain ⟨search,exit,finish⟩ := run s tree pay data
  refine ⟨search,?_,finish⟩
  intro t j hj path
  obtain ⟨miss,room⟩ := exit t j hj path
  refine ⟨?_,room⟩
  intro l retry
  have fuel := live.fuel.2
  have outcome := P.retry loaded T (SaltWire.hide z h) (n := n) (by omega) b sel
    (Attached.stage l) (miss l retry)
  unfold post
  rw [outcome]
  exact retry

/-- The chosen tree sets up the scan. Every paid branch from a live state
uses the same visit as the replay proof. -/
theorem StageTasks.start {sk : SecretKey} {tree : MachineState}
    (choice : Chosen (initialState images2752 .sign (sk,m)) mark tree)
    (work : StageTasks P T (initialState images2752 .sign (sk,m)) h mark m) :
    let entry := initialState images2752 .sign (sk,m)
    let model := bridge2 T mark P.visit m entry (SaltWire.hide entry h)
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧
      Live entry h mark (inv entry h mark) (2^25) 26 ([],fun _ => 0) v ∧
      (∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (tree.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1) ∧
      PaidOnly entry h mark (inv entry h mark) model := by
  have loaded := (Alias29.Images.StartupGuard.initial_inputs images2752 sk m rfl rfl
    layout_ok size_lt_limit).message
  obtain ⟨v,j,c,hj,hc,live,run⟩ := setup (input := (sk,m)) choice h
  exact ⟨v,j,c,hj,hc,live,run,paid (input := (sk,m)) (work.pair loaded).remaining⟩

end
end Alias29.U2752.Signer.Scan.VisitData
