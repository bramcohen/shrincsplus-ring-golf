import Uniform2752JoinCold
import SignRouteTree

/-! After the leaf routine, run the ports and frame installer and
start the search at frame one. No child has been requested yet. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer (Tree)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.Digest (Place)
open TopBatch (w read)
open JoinSweep (Plan Travel ModeZero AllSaved Covered RootData Offers AtSeek Issued cost)
open LowerFrames (seekPC base)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {s t u : MachineState} {l : Layer} {plan r : Plan} {out : List Pair}
  {q : Hash} {T : Tree} {f : Tree.Prepare} {n : Nat}

theorem loaded_at_root (ready : LowerFrames.Ready l s t)
    (saved : AllSaved plan l q t T f)
    (left : plan.label 2 = LowerFrames.modulus l 1)
    (right : plan.label 3 = LowerFrames.modulus l 1) :
    JoinLoaded plan l q t T f [] := by
  obtain ⟨data,st⟩ := JoinSweep.initial_root ready plan left right
  have count := LowerFrames.count_le l
  have len := LowerFrames.length_eq l
  refine ⟨saved,JoinSweep.initial_covered ready,⟨ready.batch,ready.saved,ready.root,?_,
    ready.mode,ready.packet,ready.size,ready.output,ready.radix⟩,ready.control,?_,data,st⟩
  · rw [ready.last,show LowerFrames.count l-1 = LowerFrames.length l by omega];rfl
  · rw [ready.index]
    apply ready.mem _ (by decide) (by decide)
    right
    change base (LowerFrames.length l+1) ≤ 0xb2008
    unfold base
    omega

structure Setup (plan : Plan) (l : Layer) (q : Hash) (s : MachineState)
    (T : Tree) (f : Tree.Prepare) : Prop where
  layer : T.layer = Tip.JoinTip.layer l
  left : plan.label 2 = LowerFrames.modulus l 1
  right : plan.label 3 = LowerFrames.modulus l 1
  saved : ∀ t, LowerFrames.Ready l s t → AllSaved plan l q t T f

theorem Setup.run (z : Setup plan l q s T f) (pc : s.pc = LowerFrames.resumePC l)
    (env : Environment l s) (p : Place) :
    ∃ t n, Run q s t n ∧ n ≤ JoinSweep.cost plan.charge (LowerFrames.count l-2) +
      (LowerFrames.offers l).toNat ∧ End p l s t := by
  obtain ⟨a,ports,port⟩ := LowerFrames.ports_run pc
  obtain ⟨b,k,c,frames,_,_,exit⟩ := LowerFrames.run port.pc
  have ready := LowerFrames.prepare port exit
  have loaded := loaded_at_root ready (z.saved b ready) z.left z.right
  have keep := prepared ready
  have link : b.getMem 0xb2000 = s.getMem 0xb2000 := by
    apply ready.mem _ (by decide) (by decide)
    right
    change base (LowerFrames.length l+1) ≤ 0xb2000
    rw [LowerFrames.length_eq]
    have := LowerFrames.count_le l
    unfold base
    omega
  have state : Environment l b :=
    ⟨ready.state.trans env.state,link.trans env.link,keep.counts env.tab⟩
  obtain ⟨t,n,path,price,done⟩ := loaded.run ⟨exit.pc,exit.root⟩ z.layer state p
  have first : Run q s b 0 := .steps (ports.trans frames)
  rw [initialized ready] at price
  exact ⟨t,_,first.trans path,by omega,done.pre keep⟩

#print axioms loaded_at_root
#print axioms Setup.run
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
