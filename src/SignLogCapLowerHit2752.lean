import SignLogCapLowerDelivery2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent)
open LogHeads.Scan (Suffix Held saved cur)
open LogHeads (scanning)
open LogHeads.FreshDraw (RootState)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layer} {s t : MachineState} {j k n m step : ℕ} {d y : Word}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {xs : List Word}

theorem root_write (state : RootState s 0x92040 step)
    (ref : t.getReg .x6 = 0x92040) (mode : t.getReg .x7 = 0)
    (v : BitVec 32) (mem : t.mem = (s.setWord32 0x9205c v).mem) :
    RootState t 0x92040 step := by
  have word (off : ℕ) (valid : accessValid (0x92040 + BitVec.ofNat 64 off) 4 = true)
      (ne : (0x9205c : Word) ≠ 0x92040 + BitVec.ofNat 64 off) :
      TopSeek.word t 0x92040 off = TopSeek.word s 0x92040 off := by
    rw [TopSeek.word_eq_getWord32 (by decide),TopSeek.word_eq_getWord32 (by decide)]
    have eq := LogHeads.Append.other_link (s := s) (by decide) valid ne v
    simp only [LogHeads.Append.pointer,WordMem.getWord32_eq,MachineState.getMem,mem] at eq ⊢
    exact eq
  exact ⟨state.layout,state.stepLt,ref,mode,(word 16 (by decide) (by decide)).trans state.leftPtr,
    (congrArg BitVec.toNat (word 24 (by decide) (by decide))).trans state.stepVal⟩

theorem OnScan.hit (r : OnScan l step s) (ctrl : s.getReg .x3 = 0xb2000)
    (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (suffix : Suffix s (live l j n) (y::xs) d) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 19 ∧ Delivery l s t y ∧
      RootState t 0x92040 step ∧ Resident l j n t ps ends ∧ Resident l k m t qs rest ∧
      Held t (live l j n) xs d ∧ t.mem = (s.setWord32 0x9205c ((y+28).truncate 32)).mem ∧
      ∀ z : Reg, z ∉ [.x1,.x16,.x17,.x18,.x21,.x23] → t.getReg z = s.getReg z := by
  obtain ⟨u,c,run,cost,out,one,two,result⟩ :=
    a.scanCall b r.pc r.tag r.state.rootReg r.limit r.atRoot suffix
  rcases result with empty|⟨x,ys,eq,_,pc,reg,mem,_,held⟩
  · cases empty.1
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  have root : u.getReg .x4 = 0x92040 := (out.regs .x4 (by decide)).trans r.atRoot
  have ref : u.getReg .x6 = 0x92040 := (out.regs .x6 (by decide)).trans r.state.rootReg
  have mode : u.getReg .x7 = 0 := (out.regs .x7 (by decide)).trans r.state.lazyMode
  have side : u.getReg .x14 = s.getReg .x14 := out.regs .x14 (by decide)
  have supplier : u.getReg .x20 = s.getReg .x20 := out.regs .x20 (by decide)
  have finish := orient pc (root.trans ref.symm) reg side
  rw [supplier] at finish
  let pair := order (s.getReg .x14) (s.getReg .x20) y
  let t := Orient.placed l u pair.1 pair.2
  rw [cur,r.atRoot] at mem
  have write : t.mem = (s.setWord32 0x9205c ((y+28).truncate 32)).mem := mem
  refine ⟨t,_,run.trans finish,by omega,
    ⟨rfl,(out.regs .x3 (by decide)).trans ctrl,out.regs .x2 (by decide),root,ref,mode,
      rfl,?_⟩,root_write r.state ref mode _ write,one.mem rfl,two.mem rfl,
      hold_placed held l _ _,write,?_⟩
  · intro w hw
    exact (congrFun write w).trans (MachineState.getMem_setMem_ne (fun e => hw e))
  · intro z hz
    have keep := out.regs z (by cases z <;> first | exact absurd hz (by decide) | decide)
    cases z <;> first | exact absurd hz (by decide) | exact keep

#print axioms root_write
#print axioms OnScan.hit
end Alias29.U2752.LogHeap.Meter
