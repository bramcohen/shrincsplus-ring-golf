import SignLogA5MenuSides2752

/-! See SignLogA5MenuSides2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Cached (Args Valid ptr Side WalkRegs)
open Uniform2752.Digest (Place)
open Issue (Prefix TracePrefix ownerStop)
open Cache (Slot Paired Hot addrOf halfSlot halfAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {g : Args} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25}

open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open Alias29.U2752.Signer.Scan.Stores.Cached (query words tag)
variable {l r : Word}

private theorem lowTag (s : MachineState) (l r : Word) : (tag s l r).toNat % 4096 = 1280 := by
  have eq : (tag s l r).setWidth 12 = (1280#64).setWidth 12 := by
    ext i hi
    simp [tag,BitVec.getElem_setWidth,BitVec.getElem_shiftLeft,
      show ¬ 40 ≤ i by omega,show ¬ 41 ≤ i by omega,show i < 64 by omega,
      show i < 40 by omega,show i < 41 by omega]
  have out := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth] at out
  exact out

private theorem lowPosition (x y : Word) :
    (x ||| (y <<< (48 : Nat))).toNat % 2^48 = x.toNat % 2^48 := by
  have eq : (x ||| (y <<< (48 : Nat))).setWidth 48 = x.setWidth 48 := by
    ext i hi
    simp [BitVec.getElem_setWidth,BitVec.getElem_shiftLeft,
      show ¬ 48 ≤ i by omega,show i < 64 by omega,show i < 48 by omega]
  have out := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth] at out
  exact out

theorem allowed (pos : OfferAt p s) (g : Args) (l r : Word) :
    permitted (.leaf p) (query s g l r) := by
  have w : Packets.w0 (query s g l r) % 4096 = 1280 := by
    rw [Packets.w0,query,query_word 1 le_rfl _ (by decide),words]
    exact lowTag s l r
  apply Packets.root_permitted p rfl (by omega) (by omega)
  rw [Packets.w1,query,query_word 1 le_rfl _ (by decide),words,lowPosition,pos.pos,
    Nat.mod_eq_of_lt (Packets.pos_lt p)]

theorem common (la : OfferAt p s) (lb : OfferAt p t) (pair : Paired L s t)
    {x y : Slot h} (a : x ∈ L) (b : y ∈ L) (g : Args) :
    query t g (addrOf x) (addrOf y) = query s g (addrOf x) (addrOf y) := by
  have first := (pair.live x a).root
  have second := (pair.live y b).root
  simp only [Signer.MenuChain.load,Signer.MenuChain.Triple.mk.injEq] at first second
  have pos := BitVec.eq_of_toNat_eq (lb.pos.trans la.pos.symm)
  have eq : words t g (addrOf x) (addrOf y) = words s g (addrOf x) (addrOf y) := by
    funext j
    match j with
    | 0 => simp only [words,tag,first.2.2,second.2.2]
    | 1 => simp only [words,pos]
    | 2 => exact first.1
    | 3 => exact first.2.1
    | 4 => exact second.1
    | 5 => exact second.2.1
    | _+6 => rfl
  rw [query,query,eq]

private def rootBlocks : Walk.Blocks :=
  [(0x6f60,Alias29.U2752.Signer.Scan.Stores.Cached.rootCode),(0x6fc0,Alias29.U2752.Signer.Scan.Stores.Cached.replyCode)]

private theorem oldCode : Walk.Placed Signer.image rootBlocks :=
  ⟨Alias29.U2752.Signer.Scan.Stores.Cached.root_at,Alias29.U2752.Signer.Scan.Stores.Cached.reply_at,trivial⟩

private theorem newCode : Walk.Placed image rootBlocks := by
  refine ⟨?_,?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

structure Answer (g : Args) (s t : MachineState) (a : BitVec 256) : Prop where
  pc : t.pc = s.getMem 0x1928 &&& ~~~1#64
  ports : Alias29.U2752.Signer.Scan.Stores.Cached.Ports t
  regs : Alias29.U2752.Signer.Scan.Stores.Cached.regs t = Alias29.U2752.Signer.Scan.Stores.Cached.saved s
  root : Alias29.U2752.Signer.Scan.Stores.Cached.Root g a t
  position : t.getMem 0x2008 = s.getMem 4320
  frame : ∀ z, Alias29.U2752.Signer.Scan.Stores.Cached.OutsidePacket z → Alias29.U2752.Signer.Scan.Stores.Cached.Away g z → t.getMem z = s.getMem z
  walk : WalkRegs s t

theorem rootBlocksRun (q : Hash) (valid : Valid g) (pos : OfferAt p s) (pc : s.pc = 0x6f60)
    (ready : Alias29.U2752.Signer.Scan.Stores.Cached.Ready g s) (hl : Alias29.U2752.Signer.Scan.Stores.Cached.Half l) (hr : Alias29.U2752.Signer.Scan.Stores.Cached.Half r)
    (left : s.getWord32 (g.link 0) = l.truncate 32)
    (right : s.getWord32 (g.link 1) = r.truncate 32)
    (exit : ¬ Direct.inside Issue.OwnerExit.windows (s.getMem 0x1928 &&& ~~~1#64)) :
    ∃ t, GoodBlocks q ownerStop (.leaf p) s t 50 1 ∧ Answer g s t (q (query s g l r)) := by
  obtain ⟨u,pre,op,atCall,reg,mem,w⟩ := Alias29.U2752.Signer.Scan.Stores.Cached.root_packet_walk pc valid ready hl hr left right
  have before := Walk.ownerSteps oldCode newCode
    (show Walk.ownerCheck rootBlocks 23 s.pc by rw [pc]; decide +kernel) pre le_rfl
  have placed : CodeAt image 0x6f60 Alias29.U2752.Signer.Scan.Stores.Cached.rootCode := newCode.1
  have ecall := (CodeAt.fetch_at placed 23 _ rfl u atCall).trans decode_ecall
  have call : GoodBlocks q ownerStop (.leaf p) u (writeHash u (q (query s g l r))) 1 1 := by
    rw [← op.input]
    have go : ¬ ownerStop u := by unfold ownerStop; rw [atCall]; decide
    refine ⟨Prefix.hash go ecall op.mode op.valid,[hashInput u],
      TracePrefix.hash go ecall op.mode op.valid,?_,?_⟩
    · intro x mem
      rw [List.mem_singleton] at mem
      rw [mem,op.input]
      exact allowed pos g l r
    · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,op.input,query]
        using mkQuery_blocks 1 le_rfl (words s g l r)
  obtain ⟨t,post,done,x27⟩ := Alias29.U2752.Signer.Scan.Stores.Cached.answer_walk atCall valid reg (q (query s g l r))
  have start : (writeHash u (q (query s g l r))).pc = 0x6fc0 := congrArg (· + 4) atCall
  have after := Walk.ownerSteps oldCode newCode
    (show Walk.ownerCheck rootBlocks 26 (writeHash u (q (query s g l r))).pc by
      rw [start]; decide +kernel) post le_rfl
  have ret := done.pc.trans (congrArg (· &&& ~~~1#64) (mem _ (.inl (by decide))))
  have first := quietBlocks q p before (by rw [atCall]; decide)
  have last := quietBlocks q p after (by rw [ret]; exact exit)
  exact ⟨t,(first.trans call).trans last,
    ret,done.ports,done.regs.trans mem.saved,done.root,done.position.trans (mem _ (.inl (by decide))),
    fun z hz away => (done.frame z hz away).trans (mem z hz),
    done.x26.trans w.x26,x27.trans w.x27⟩

theorem root (q : Hash) (valid : Valid g) (pos : OfferAt p s) (pc : s.pc = 0x6f60)
    (ready : Alias29.U2752.Signer.Scan.Stores.Cached.Ready g s) (hl : Alias29.U2752.Signer.Scan.Stores.Cached.Half l) (hr : Alias29.U2752.Signer.Scan.Stores.Cached.Half r)
    (left : s.getWord32 (g.link 0) = l.truncate 32)
    (right : s.getWord32 (g.link 1) = r.truncate 32)
    (exit : ¬ Direct.inside Issue.OwnerExit.windows (s.getMem 0x1928 &&& ~~~1#64)) :
    ∃ t, good q ownerStop (.leaf p) s t 50 ∧ Answer g s t (q (query s g l r)) := by
  obtain ⟨t,path,out⟩ := rootBlocksRun q valid pos pc ready hl hr left right exit
  exact ⟨t,path.good,out⟩

#print axioms allowed
#print axioms common
#print axioms root
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
