import SignLogCapMenuRoot2752
import SignMenuRun2752

/-! See docs/reduction/SignLogCapChildMenu2752.md. Retain the 50-step
prefix in the root argument of SignMenuRun2752. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid ptr)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.TargetStages.Issue.Menu.Root (packet request answer)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {s t u : MachineState} {g : Args}

private theorem menuLinkNe (v : Valid g) (z : Word)
    (out : z.toNat < 0x1928 ∨ 0x800000 ≤ z.toNat) : z ≠ g.dest+16 := by
  rintro rfl
  rw [v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at out
  have lo := v.lo
  have hi := v.hi
  omega

structure RootSetup (g : Args) (s t : MachineState) : Prop where
  pc : t.pc = 0x6f60
  ready : Cached.Ready g t
  saved : Cached.saved t = Cached.regs s
  left : t.getWord32 (g.link 0) = (Cached.ptr g s 0).truncate 32
  right : t.getWord32 (g.link 1) = (Cached.ptr g s 1).truncate 32
  frame : Frame g s t
  walk : Cached.WalkRegs s t

private theorem menuReturn {z : MachineState} {a : BitVec 256} (v : Valid g)
    (start : RootSetup g s t) (f : Cached.Frame t u) (x : u.getReg .x26 = t.getReg .x26)
    (done : Cached.Completed g u z a) : Returned g s z := by
  have store := f.saved.trans start.saved
  have ra : u.getMem 0x1928 = s.getReg .x1 := congrArg Prod.fst store
  have links (i : Nat) (hi : i < 2) : z.getWord32 (g.link i) = t.getWord32 (g.link i) := by
    rw [← f.link v hi]
    unfold MachineState.getWord32
    rw [done.frame _ (v.link_away hi).1 (v.link_away hi).2]
  refine ⟨done.pc.trans (congrArg (· &&& ~~~1#64) ra),done.ports,done.regs.trans store,
    ⟨_,done.root⟩,(links 0 (by decide)).trans start.left,(links 1 (by decide)).trans start.right,
    ?_,?_,done.x26.trans (x.trans start.walk.x26)⟩
  · exact done.position.trans ((f _ (.inl (by decide))).trans
      (start.frame _ (by decide) (.inl (by decide)) (menuLinkNe v _ (by decide))))
  · intro p hp ok away other
    have outside : Cached.OutsidePacket p := ok.imp_right And.left
    exact (done.frame _ outside away).trans ((f _ outside).trans (start.frame _ hp ok other))

theorem RootSetup.position (ready : RootSetup g s u) (v : Valid g) :
    u.getMem 4320 = s.getMem 4320 :=
  ready.frame _ (by decide) (.inl (by decide)) (menuLinkNe v _ (by decide))

theorem RootSetup.finish (ready : RootSetup g s u) (v : Valid g) (q : Hash) :
    ∃ t, Prefix SignerLog.image q ownerStop u t 50 ∧ Returned g s t ∧
      Cached.Root g (q (rootRequest g s u)) t ∧ t.getReg .x27 = s.getReg .x27 ∧
      ∀ z : Word, 0x80000 ≤ z.toNat → z.toNat < 0x100000 → t.getMem z = u.getMem z := by
  obtain ⟨a,ea,op,pa,ca,fa,xa⟩ := Cached.root_packet_walk ready.pc v ready.ready
    (v.half (show 0<2 by decide) s) (v.half (show 1<2 by decide) s) ready.left ready.right
  have pre := packet.run q ea (by rw [ready.pc]; decide) (by rw [ready.pc]; decide)
  have call := request.hash q (by rw [pa]; rfl) op.op op.mode op.valid
  obtain ⟨t,et,out,r27⟩ := Cached.answer_walk pa v ca (q (hashInput a))
  have pc : (writeHash a (q (hashInput a))).pc = 0x6fc0 := congrArg (· + 4) pa
  have post := SignerLog.Scan.TargetStages.Issue.Menu.Root.answer.run q et (by rw [pc]; decide) (by rw [pc]; decide)
  refine ⟨t,(pre.trans call).trans post,menuReturn v ready fa xa.x26 out,?_,
    r27.trans (xa.x27.trans ready.walk.x27),?_⟩
  · have query : hashInput a = rootRequest g s u := op.input
    rw [← query]
    exact out.root
  · intro z lo hi
    have outside : Cached.OutsidePacket z := Or.inr (by omega)
    refine (out.frame z outside ?_).trans (fa z outside)
    have low := v.lo
    constructor
    · rintro rfl; omega
    · rintro rfl
      rw [v.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at hi
      omega

#print axioms menuLinkNe
#print axioms RootSetup.finish
end Alias29.U2752.Signer.Scan.Stores.Menu
