import SignLogPackTransport2752
import SignPackValid

/-! Valid packer inputs reach the status test with x10 set to one.
See SignLogPackControl2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s : MachineState}

private theorem call_at : CodeAt image 0x74a4 [0x03013503,0xd75fe0ef] :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem enter (h : Hash) (pc : s.pc = 0x74a4) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Prefix image h ownerStop s t 2 ∧ t.pc = 0x621c ∧ t.getReg .x1 = 0x74ac ∧
      t.getReg .x10 = s.getMem 0x1900 ∧ t.mem = s.mem := by
  let u := (s.setReg .x10 (s.getMem 0x1900)).setPC 0x74a8
  let v := (u.setReg .x1 0x74ac).setPC 0x621c
  have load : fetch image s = some (.base (.LD .x10 .x2 48)) :=
    (CodeAt.fetch_at call_at 0 _ rfl s pc).trans rfl
  have step : ordinaryStep s (.base (.LD .x10 .x2 48)) = some u := by
    rw [classify_sound (m := .load .d .x10 .x2 48#64) rfl, Micro.exec, base, pc]
    rfl
  have jump : fetch image u = some (.base (.JAL .x1 (BitVec.ofInt 21 (-4748)))) :=
    (CodeAt.fetch_at call_at 1 _ rfl u rfl).trans rfl
  have jumpstep : ordinaryStep u (.base (.JAL .x1 (BitVec.ofInt 21 (-4748)))) = some v := by
    change some ((u.setReg .x1 0x74ac).setPC (0x74a8 + signExtend21 (BitVec.ofInt 21 (-4748)))) = _
    rw [show 0x74a8 + signExtend21 (BitVec.ofInt 21 (-4748)) = 0x621c by decide +kernel]
  have a : Prefix image h ownerStop s u 1 :=
    Prefix.ordinary (by unfold ownerStop; rw [pc]; decide) load step
  have b : Prefix image h ownerStop u v 1 :=
    Prefix.ordinary (by change ¬ ((0x74a8 : Word) = 0x8ce8 ∨ (0x74a8 : Word) = 0x136c); decide) jump jumpstep
  exact ⟨v,a.trans b,rfl,rfl,rfl,rfl⟩

structure ValidCall (s : MachineState) : Prop where
  pc : s.pc = 0x74a4
  base : s.getReg .x2 = 0x18d0
  values : ∃ k : Fin 4, s.getMem 0x1900 = BitVec.ofNat 64 k.val ∧ Signer.PackValid.Valid s.mem k

theorem valid_body {u : MachineState} {k : Fin 4} (h : Hash)
    (pc : u.pc = 0x621c) (link : u.getReg .x1 = 0x74ac)
    (profile : u.getReg .x10 = BitVec.ofNat 64 k.val) (valid : Signer.PackValid.Valid u.mem k) :
    ∃ t n, Prefix image h ownerStop u t n ∧ n ≤ 80435 ∧
      t.pc = 0x74ac ∧ t.getReg .x10 ≠ 0 := by
  have safe : Safe u := by
    refine ⟨by rw [pc]; decide,link,?_⟩
    rw [pc]
    intro hi
    exact absurd hi (by decide)
  obtain ⟨z,d,c,run,le,cap,keep,high,temp,_⟩ :=
    Signer.PackValid.body pc profile valid
  obtain ⟨v,copy,last,regs,_,_⟩ := Signer.PackTail.transfer high temp
  have ret : (Signer.PackTail.returned v 1).pc = 0x74ac := by
    change v.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide),keep,link]
    rfl
  have path := transport ((run.trans copy).trans (Signer.PackTail.accept last)) h (Or.inl safe) ret
  refine ⟨_,_,path,by omega,ret,?_⟩
  exact (show (1 : Word) ≠ 0 by decide)

theorem ValidCall.path (ok : ValidCall s) (h : Hash) :
    ∃ t n, Prefix image h ownerStop s t n ∧ n ≤ 80437 ∧
      t.pc = 0x74ac ∧ t.getReg .x10 ≠ 0 := by
  obtain ⟨k,prof,valid⟩ := ok.values
  obtain ⟨u,enterRun,pc,link,profile,mem⟩ := enter h ok.pc ok.base
  obtain ⟨t,n,path,le,last,ok'⟩ := valid_body h pc link (profile.trans prof) (by rw [mem]; exact valid)
  exact ⟨t,_,enterRun.trans path,by omega,last,ok'⟩

#print axioms valid_body
#print axioms enter
#print axioms ValidCall.path
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
