import SignLogStraight2752
import SignLogSaltParse2752
import SignLogAppend2752
import SignMenuCachedRoot

/-! The owner menu reads its two linked halves, issues the root request
and returns through the saved link. Both code windows on the log image
match the original signer, including the final indirect jump. -/
namespace Alias29.U2752.SignerLog.MenuRoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Cached
open SignLoop.Counter (TPrefix)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

variable {s t : MachineState} {g : Args} {l r : Word}

private theorem setup_code : CodeAt image 0x6f60 rootCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem reply_code : CodeAt image 0x6fc0 replyCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem packet (pc : s.pc = 0x6f60) (v : Valid g) (c : Ready g s)
    (hl : Half l) (hr : Half r)
    (left : s.getWord32 (g.link 0) = l.truncate 32)
    (right : s.getWord32 (g.link 1) = r.truncate 32) :
    ∃ t, Steps image s 23 23 t ∧ Issued.QueryAt image (query s g l r) t ∧
      t.pc = 0x6fbc ∧ Ready g t ∧ Frame s t ∧ WalkRegs s t := by
  obtain ⟨t,run,op,atHash,ports,keep,regs⟩ := root_packet_walk pc v c hl hr left right
  have fetch := CodeAt.fetch_at setup_code 23 0x73 rfl t (by rw [atHash]; rfl)
  exact ⟨t,Straight.transfer root_at setup_code (by decide) pc run (by decide),
    ⟨fetch.trans decode_ecall,op.mode,op.valid,op.input⟩,atHash,ports,keep,regs⟩

theorem reply (pc : s.pc = 0x6fbc) (v : Valid g) (c : Ready g s) (a : BitVec 256) :
    ∃ t, Steps image (writeHash s a) 26 29 t ∧ Completed g s t a ∧ WalkRegs s t := by
  obtain ⟨t,run,out,radix⟩ := answer_walk pc v c a
  have start : (writeHash s a).pc = 0x6fc0 := congrArg (· + 4) pc
  exact ⟨t,Straight.transfer reply_at reply_code (by decide) start run (by decide),
    out,out.x26,radix⟩

theorem run (h : Hash) (pc : s.pc = 0x6f60) (v : Valid g) (c : Ready g s)
    (hl : Half l) (hr : Half r)
    (left : s.getWord32 (g.link 0) = l.truncate 32)
    (right : s.getWord32 (g.link 1) = r.truncate 32) :
    ∃ u, TPrefix image h (Eq u) s [query s g l r] 1 52 ∧
      Completed g s u (h (query s g l r)) ∧ WalkRegs s u := by
  obtain ⟨t,pre,op,here,ports,keep,regs⟩ := packet pc v c hl hr left right
  obtain ⟨u,post,out,walk⟩ := reply here v ports (h (query s g l r))
  refine ⟨u,.steps pre (.hash op (.steps post (.next rfl))),?_,walk.trans regs⟩
  exact ⟨out.pc.trans (congrArg (· &&& ~~~1#64) (keep _ (.inl (by decide)))),
    out.ports,out.regs.trans keep.saved,out.root,out.position.trans (keep _ (.inl (by decide))),
    fun z hz away => (out.frame z hz away).trans (keep z hz),out.x26.trans regs.x26⟩

theorem log {fs : History Place} {a : BitVec 256} (v : Valid g) (out : Completed g s t a)
    (inv : Keys.LogInv fs s) : Keys.LogInv fs t := by
  apply inv.frame
  intro i hi
  have x := v.lo
  have y := v.dest_add 8 (by decide)
  apply out.frame
  · right; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega
  · constructor <;> intro eq <;> have h := congrArg BitVec.toNat eq <;>
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h <;> omega

#print axioms packet
#print axioms reply
#print axioms run
#print axioms log
end Alias29.U2752.SignerLog.MenuRoot
