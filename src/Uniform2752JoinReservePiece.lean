import Uniform2752JoinReserveLoop

/-! Connect arbitrary physical seek and recovery invariants to the
installed lower call, including the prologue and the caller's frame. -/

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


open JoinSweep.Physical (reserve reserve_retry)
variable {I J : MachineState → Prop} {p : Place}


open JoinSweep (producerLimit)
open JoinSweep.Physical (reserve_le)
variable {A : Word → Prop} {old decoded : MachineState} {L : MachineState → Prop}
    {b leafPrice : Nat}

theorem PhysicalSeek.from_leaf (search : PhysicalSeek q p l I J)
    (recover : PhysicalRecovery q p l J)
    (init : ∀ t, LowerFrames.Ready l s t → I t)
    (pc : s.pc = LowerFrames.resumePC l) (env : Environment l s) :
    ∃ t n, Run q s t n ∧ n ≤ producerLimit l + (LowerFrames.offers l).toNat ∧
      End p l s t := by
  obtain ⟨a,ports,port⟩ := LowerFrames.ports_run pc
  obtain ⟨b,k,c,frames,_,_,exit⟩ := LowerFrames.run port.pc
  have ready := LowerFrames.prepare port exit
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
  obtain ⟨t,n,path,price,done⟩ := search.run recover (init b ready) ⟨exit.pc,exit.root⟩ state
  have first : Run q s b 0 := .steps (ports.trans frames)
  rw [initialized ready] at price
  have bound := reserve_le l b
  exact ⟨t,_,first.trans path,by omega,done.pre keep⟩

theorem PhysicalSeek.piece (search : PhysicalSeek q p l I J)
    (recover : PhysicalRecovery q p l J)
    (init : ∀ v t, L v → LowerFrames.Ready l v t → I t)
    (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old)) (leaves : Leaves q l s L leafPrice) :
    PaidSign.Piece image q (fun t => Report A p l s t ∧ Preserved s t) s
      (leafPrice + producerLimit l + (LowerFrames.offers l).toNat) := by
  have counts := allCounts.preserve (t := s) tab (fun x hx => req.extra x (covers x hx))
  obtain ⟨a,go,enter⟩ := LowerFrames.entry req.pc
  rw [req.link] at enter
  obtain ⟨v,k,path,price,out,data⟩ := leaves a enter
  have keep := (prologue enter).trans out.frame
  have env : Environment l v :=
    ⟨out.base.trans ((enter.kept .x2 (by decide)).trans req.base),out.link.trans enter.saved,
      keep.counts counts⟩
  obtain ⟨t,m,rest,limit,done⟩ :=
    search.from_leaf recover (fun w ready => init v w data ready) out.pc env
  have first : Run q s a 0 := .steps go
  have combined := done.pre keep
  obtain ⟨o,w⟩ := (first.trans (path.trans rest)).piece
    (post := fun t => Report A p l s t ∧ Preserved s t) ⟨combined.report ok,combined.frame⟩
  exact ⟨o,w.weaken (by omega) le_rfl⟩

#print axioms PhysicalSeek.piece
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
