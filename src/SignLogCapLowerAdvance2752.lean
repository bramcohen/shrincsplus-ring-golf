import SignLogCapLowerHit2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Transfer Safe)
open LowerFrames (seekPC)
open LogHeads (advancePC scanning)
open LogHeads.Scan (Suffix)
open LogHeads.FreshDraw (RootState RootFresh advance_half_step)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layer} {s t : MachineState} {j k n m step : ℕ} {d : Word}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word}

def ExceptRoot (s t : MachineState) := ∀ a : Word, a ≠ 0x92058 → t.getMem a = s.getMem a

theorem ExceptRoot.pointer (e : ExceptRoot s t) {q : Word} (hi : 0xc0000 ≤ q.toNat) :
    LogHeads.Append.pointer t q = LogHeads.Append.pointer s q := by
  have ne : alignToDword q ≠ 0x92058 := by
    intro eq
    have num := congrArg BitVec.toNat eq
    rw [alignToDword_toNat,show (0x92058 : Word).toNat = 0x92058 by rfl] at num
    omega
  rw [LogHeads.Append.pointer,LogHeads.Append.pointer,WordMem.getWord32_eq,
    WordMem.getWord32_eq,e _ ne]

theorem ExceptRoot.transfer (e : ExceptRoot s t) (base : t.getReg .x2 = s.getReg .x2) :
    Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 := by
  refine ⟨⟨base,e _ (by decide),e _ (by decide),?_⟩,e _ (by decide)⟩
  intro w hw
  apply e
  rintro rfl
  exact absurd hw (by unfold Safe; decide)

theorem Resident.advance (a : Resident l j n s ps ends) (e : ExceptRoot s t) :
    Resident l j n t ps ends := by
  refine ⟨a.row,a.size,a.bank.frame (fun i => e.pointer (head_span a.row i).1) ?_,a.len⟩
  intro x hx
  exact e.pointer ((list_span a.valid.le).1.trans ((room_live a.valid a.size hx).inside a.valid).lo)

theorem OnScan.advance (r : OnScan l step s) (bound : step+1 < 2^32)
    (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (suffix : Suffix s (live l j n) [] d) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 18 ∧ t.pc = seekPC l ∧
      RootFresh t 0x92040 (step+1) ∧ Resident l j n t ps ends ∧ Resident l k m t qs rest ∧
      ExceptRoot s t ∧ Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧
      ∀ z : Reg, z ∉ .x1 :: TopSeek.scratch → t.getReg z = s.getReg z := by
  obtain ⟨u,c,run,cost,out,_,_,result⟩ :=
    a.scanCall b r.pc r.tag r.state.rootReg r.limit r.atRoot suffix
  rcases result with ⟨_,pc,mem⟩|⟨x,ys,eq,_⟩
  · have root : u.getReg .x4 = 0x92040 := (out.regs .x4 (by decide)).trans r.atRoot
    have ref : u.getReg .x6 = 0x92040 := (out.regs .x6 (by decide)).trans r.state.rootReg
    have mode : u.getReg .x7 = 0 := (out.regs .x7 (by decide)).trans r.state.lazyMode
    have ix : u.getReg .x13 = BitVec.ofNat 64 step := (out.regs .x13 (by decide)).trans r.index
    have state : RootState u 0x92040 step := by
      refine ⟨r.state.layout,r.state.stepLt,ref,mode,?_,?_⟩
      · simp only [TopSeek.word,MachineState.getMem,mem]
        exact r.state.leftPtr
      · simp only [TopSeek.word,MachineState.getMem,mem]
        exact r.state.stepVal
    obtain ⟨t,adv,here,fresh,_,regs,_,frame⟩ := advance_half_step (lower_window l)
      (pc.trans (by cases l <;> rfl)) state root ix bound
    have e : ExceptRoot s t := fun w hw => (frame w hw).trans (congrFun mem w)
    have keep (z : Reg) (hz : z ∉ .x1 :: TopSeek.scratch) : t.getReg z = s.getReg z := by
      have one := out.regs z (by cases z <;> first | exact absurd hz (by decide) | decide)
      have two := regs z (by cases z <;> first | exact absurd hz (by decide) | decide)
      cases z <;> first | exact absurd hz (by decide) | exact two.trans one
    have tr := e.transfer (keep .x2 (by decide))
    exact ⟨t,_,run.trans adv,by omega,here,fresh,a.advance e,b.advance e,e,tr.1,tr.2,keep⟩
  cases eq

#print axioms Resident.advance
#print axioms OnScan.advance
end Alias29.U2752.LogHeap.Meter
