import SignLogHT3Builder2752
import SignLogTopCallCode
import SignLogTopFramesCode
import SignHT3LegacyCode2752
import SignLogFirstTip
import HT3Launch2752
import HT3HeapKept

/-! See docs/reduction/SignLogHT3Launch2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Builder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.FirstEntry (words Stored)
open HT3.Launch (payload_eq)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s : MachineState}

theorem installed (pc : s.pc = 0x583c) :
    ∃ v k z, Steps image s k z v ∧ k ≤ z ∧ z ≤ 61078 ∧ HT3.Frames.First 0x5b40 s v := by
  obtain ⟨t,k,z,setup,kz,cost,e⟩ := HT3.Frames.run top_frames_code pc
  obtain ⟨v,run,here,ptr,keep⟩ := first_tip e
  exact ⟨v,_,_,setup.trans run,by omega,by omega,here,ptr,
    (keep.regs _ (by decide)).trans e.start,(keep.regs _ (by decide)).trans e.batch,
    (keep.regs _ (by decide)).trans e.saved,(keep.regs _ (by decide)).trans e.radix,
    (keep.regs _ (by decide)).trans e.last,
    e.kept.trans keep.regs (fun _ hr => List.mem_append_left _ hr)
      (fun _ hr => List.mem_append_right _ hr),HT3.Frames.Heap.kept e keep⟩

theorem signer {sk : SecretKey} (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ w i j, (∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel w)).charge j 380724) ∧
      i ≤ 31226465 ∧ j ≤ 89047877 ∧
      HT3.Launch.Loaded .sign h (sk.extractLsb' 128 128) (s.getReg .x1) (s.getReg .x2) w := by
  obtain ⟨v,entry,out⟩ := top_call_code.call pc
  obtain ⟨t,builder,d⟩ := tree out.pc ((out.regs _ (by decide)).trans zero) (out.seed key) h
  have ret : t.pc = 0x5808 + 0x10 := by rw [d.pc,out.ra]; rfl
  obtain ⟨i,j,hi,hj,run⟩ :=
    HT3.FirstEntry.exact_run top_call_code ret
      (SignerLog.codeAt TopHash.signerLegacy (by decide +kernel)) installed
  obtain ⟨u,path,here,record⟩ := TreeLeaf.fixed_prefix
    (cost := ⟨i,j,1,1⟩) (P := fun u a => u.pc = 0x5b40+308 ∧ Stored t u a) run h
  obtain ⟨w,k,last,le,atSeek,done⟩ :=
    HT3.FirstEntry.resume (SignerLog.codeAt TopTwins.signerLegacy (by decide +kernel))
      top_seek_code rfl here record
  obtain ⟨x,y,z,hx,hy,hz,same⟩ := payload_eq d (out.index.trans zero)
  have saved := (done.keep 0xb2000 (by decide) (by decide)).trans
    (record.link.trans (d.saved.1.trans out.saved))
  refine ⟨w,4+31165283+(i+k),4+88986548+(j+k),?_,by omega,by omega,
    atSeek,done.stack.trans (record.stack.trans (d.stack.trans (out.regs _ (by decide)))),
    saved,v,t,u,x,y,z,d,hx,hy,hz,same,?_,done⟩
  · intro fuel
    rw [show fuel+(4+31165283+(i+k)) = (((fuel+k)+i)+31165283)+4 by omega,
      entry.execute,evalWithAnswerFn_map,builder]
    change (∀ n, evalWithAnswerFn h (Riscv.execute image (n+i) t) =
      (evalWithAnswerFn h (Riscv.execute image n u)).charge j 1) at path
    rw [path,last.execute,evalWithAnswerFn_map,charge_charge,charge_charge,charge_charge]
    simp only [Nat.add_assoc]
  · rw [← same]
    exact record

end Alias29.U2752.SignerLog.HT3Builder
