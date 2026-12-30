import SignLogA5ReachSides2752

/-! Account for the root hash and ordinary reply as one segment. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores (Cached Menu)
open Cached (Args Valid ptr Side WalkRegs)
open Signer (MenuMiss)
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Hot addrOf halfSlot halfAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {g : Args} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25}

open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open Cached (query words tag)
variable {l r : Word}

private def rootBlocks : Walk.Blocks :=
  [(0x6f60,Cached.rootCode),(0x6fc0,Cached.replyCode)]

private theorem oldCode : Walk.Placed Signer.image rootBlocks :=
  ⟨Cached.root_at,Cached.reply_at,trivial⟩

private theorem newCode : Walk.Placed image rootBlocks := by
  refine ⟨?_,?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem payRoot (q : Hash) (valid : Valid g) (pos : OfferAt p s) (pc : s.pc = 0x6f60)
    (ready : Cached.Ready g s) (hl : Cached.Half l) (hr : Cached.Half r)
    (left : s.getWord32 (g.link 0) = l.truncate 32)
    (right : s.getWord32 (g.link 1) = r.truncate 32)
    (exit : ¬ Direct.inside Issue.OwnerExit.windows (s.getMem 0x1928 &&& ~~~1#64)) :
    ∃ t, Meter q p s t 50 1 2 ∧ Answer g s t (q (query s g l r)) := by
  obtain ⟨u,pre,op,atCall,reg,mem,w⟩ := Cached.root_packet_walk pc valid ready hl hr left right
  have before := Walk.ownerSteps oldCode newCode
    (show Walk.ownerCheck rootBlocks 23 s.pc by rw [pc]; decide +kernel) pre le_rfl
  have placed : CodeAt image 0x6f60 Cached.rootCode := newCode.1
  have ecall := (CodeAt.fetch_at placed 23 _ rfl u atCall).trans decode_ecall
  have call : good q ownerStop (.leaf p) u (writeHash u (q (query s g l r))) 1 := by
    rw [← op.input]
    exact goodHash (by unfold ownerStop; rw [atCall]; decide) ecall op.mode op.valid
      (by rw [op.input]; exact allowed pos g l r)
  obtain ⟨t,post,done,x27⟩ := Cached.answer_walk atCall valid reg (q (query s g l r))
  have start : (writeHash u (q (query s g l r))).pc = 0x6fc0 := congrArg (· + 4) atCall
  have after := Walk.ownerSteps oldCode newCode
    (show Walk.ownerCheck rootBlocks 26 (writeHash u (q (query s g l r))).pc by
      rw [start]; decide +kernel) post le_rfl
  have ret := done.pc.trans (congrArg (· &&& ~~~1#64) (mem _ (.inl (by decide))))
  have first := quiet q p before (by rw [atCall]; decide)
  have last := quiet q p after (by rw [ret]; exact exit)
  have trace := goodTrans _ _ _ _ _ _ _ _ (goodTrans _ _ _ _ _ _ _ _ first call) last
  have bill : RowWindow.Charge q s t 1 52 := by
    refine ⟨?_,50,trace.1,by decide⟩
    intro P ok
    have tail : FixedSegment image q P (writeHash u (q (query s g l r))) 0 29 :=
      .steps after (.next ok)
    rw [← op.input] at tail
    have paid := FixedSegment.steps before (FixedSegment.hash ecall op.mode op.valid tail)
    rw [op.input] at paid
    exact paid
  exact ⟨t,⟨trace,bill⟩,
    ret,done.ports,done.regs.trans mem.saved,done.root,done.position.trans (mem _ (.inl (by decide))),
    fun z hz away => (done.frame z hz away).trans (mem z hz),
    done.x26.trans w.x26,x27.trans w.x27⟩

#print axioms oldCode
#print axioms newCode
#print axioms payRoot
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
