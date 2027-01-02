import SignLogA5SignPick2752
import Top2752Narrow

/-! Bind both outcomes to the restricted return. See SignLogA5FullPass2752.md. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open SignerLog.HT3Clear (restricted returnedPC)
open SignerLog.HT3Walk (liveCall)
open Signer.Scan (chosenPair)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

def SignTerminal (z : MachineState) (o : Option (Tree × Tree)) : Prop :=
  TopCall.Terminal 0x5808 z (o.map (KeygenTie.narrow ∘ scanFull.pair)) ∧ TopCall.Saved z 0x1010

theorem sign_recover {T : Leaves} {x : Half} {w : MachineState} (h : SignRetryAt T x w)
    (idx : FirstIndices (.retry x)) :
    SimRun restricted w (recover T x) retrySteps (fun z o _ => SignTerminal z o) := by
  show SimRun _ w (batchDown T 822 (retryHeap x) >>= fun H => pure (rootPick H)) _ _
  refine sign_bind_flat (h.down idx) fun t H' c₁ hp _ => (sign_root_pick hp.1).conseq le_rfl ?_
  rintro z o c₂ ⟨term,saved,_⟩ _
  exact ⟨term,saved⟩

theorem sign_terminal {ls : List Leaf} {s : MachineState} (seek : sign_retrySeek ls s) :
    SimRun restricted s (fullPass (triples ls)) (rootBound + retrySteps)
      (fun z o _ => SignTerminal z o) := by
  unfold fullPass
  refine sign_bind_flat ((sign_first_retry_field ls s seek).inv (firstPass_indices _)) ?_
  rintro w o c ⟨⟨_,_,pass⟩,idx⟩ _
  cases o with
  | picked a b =>
    obtain ⟨⟨_,ro⟩,sv⟩ := pass
    refine (SimRun.of_steps_val (some (a,b)) (Steps.refl w)).conseq (Nat.zero_le _) ?_
    rintro z r d ⟨rfl,rfl,_⟩ _
    exact ⟨ro.2.2.2,sv⟩
  | retry x => exact sign_recover pass idx

def SignResult (t : MachineState) (o : Option (Tree × Tree)) (_ : ExecCost) : Prop :=
  returnedPC t ∧ ∀ p, o.map scanFull.pair = some p →
    t.getReg .x10 ≠ 0 ∧ chosenPair t =
      ((KeygenTie.narrow p).1.setWidth 129, (KeygenTie.narrow p).2.setWidth 129)

theorem sign_full {ls : List Leaf} {s : MachineState} (seek : sign_retrySeek ls s) :
    SimRun restricted s (fullPass (triples ls)) (rootBound + retrySteps + 10) SignResult := by
  refine (sign_terminal seek).then_steps_var (M := 10) ?_
  rintro z o c ⟨term,sv⟩ _
  obtain ⟨t,n,steps,le,out⟩ := liveCall.finish term sv
  refine ⟨n,n,t,le,steps,out.pc.trans (by decide),?_⟩
  intro p hp
  cases o with
  | none => cases hp
  | some ab =>
    have eq : scanFull.pair ab = p := Option.some.inj hp
    subst p
    have flag : t.getReg .x10 = 1 := out.flag
    refine ⟨by rw [flag]; decide,?_⟩
    have pair : TopCall.pair z = KeygenTie.narrow (scanFull.pair ab) := term.2.2.2.2
    have same : TopCall.pair t = TopCall.pair z := by
      unfold TopCall.pair TopCall.node
      rw [out.regs .x17 (by decide),out.regs .x18 (by decide)]
      simp only [MachineState.getMem,out.mem]
    change ((TopCall.pair t).1.setWidth 129,(TopCall.pair t).2.setWidth 129) = _
    rw [same,pair]

#print axioms sign_recover
#print axioms sign_terminal
#print axioms sign_full
end Alias29.U2752.Top.Mem
