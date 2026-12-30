import R9aDeepFirst2752

/-! See R9aDeep2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (source)

theorem HighKeep.bufferEq (keep : HighKeep s t u v)
    (old : BufferEq (w (buffer j)) i s t) (size : i ≤ 2049) :
    BufferEq (w (buffer j)) i u v := by
  intro k hk a lane
  refine keep a ?_ (old k hk a lane)
  have hx : 0xa8000 ≤ buffer j ∧ buffer j ≤ 0xb8020 := by
    unfold buffer
    split <;> decide
  have eq : source (w (buffer j)) k = w (buffer j + k*2^5) := by
    rw [source,w_shl,w_add]
  rw [eq] at lane
  rcases lane with rfl|rfl|rfl <;> rw [BitVec.toNat_add,w,BitVec.toNat_ofNat] <;> omega

structure AdvancedAt (h : Hash) (d j i n : ℕ) (s t u v : MachineState) : Prop where
  left : Charge h s u (1+n) (70+37*n)
  right : Charge h t v (1+n) (70+37*n)
  pc : u.pc = if i+1 < width d j then RingRows.pc 91 else RingRows.pc 209
  other : v.pc = if i+1 < width d j then RingRows.pc 91 else RingRows.pc 209
  l : Site d j (i+1) n u
  r : Site d j (i+1) n v
  frame : Frame s u
  frame' : Frame t v
  eq : AlignedAt d j u v
  keep : HighKeep s t u v
  radix : v.getReg .x3 = u.getReg .x3
  write : ∀ a, Lane (source (w (buffer j)) i) a → Agree u v a

theorem oneColumn (h : Hash) (l : Site d j i n s) (r : Site d j i n t)
    (x : s.pc = pc 91) (y : t.pc = pc 91) (eq : AlignedAt d j s t)
    (hi : i < width d j) (hj : j ≤ 45) : ∃ u v, AdvancedAt h d j i n s t u v := by
  obtain ⟨a,c,beg⟩ := firstCall h l r x y eq hi
  have fit : initial i j + 256*n < 2^64 := by
    have := width_max d j
    have := l.bound
    unfold initial
    omega
  obtain ⟨e,f,run⟩ := serialRun h beg.cur beg.pc beg.other (beg.l.port l.port) (beg.r.port r.port)
    (lowSlot (l.keep beg.l) hj) (lowSlot (r.keep beg.r) hj) fit beg.base beg.serial
  have ll := beg.l.trans run.l
  have rr := beg.r.trans run.r
  obtain ⟨lu,pu,site,frame⟩ := saving h run.pc (l.keep ll) hi
  obtain ⟨rv,pv,other,frame'⟩ := saving h run.other (r.keep rr) hi
  obtain ⟨keep,write⟩ := saved (l.keep ll) (r.keep rr) run.current.value
  have allKeep := (beg.keep.trans run.keep).trans (highKeep keep)
  refine ⟨_,_,((beg.left.trans run.left).trans lu).weaken (by omega),
    ((beg.right.trans run.right).trans rv).weaken (by omega),pu,pv,site,other,
    ll.mem.trans frame,rr.mem.trans frame',?_,allKeep,run.current.value.radix,write⟩
  · refine ⟨run.current.common.move frame frame',?_,?_⟩
    · change f.getReg .x31 = 0 ↔ e.getReg .x31 = 0
      rw [rr.reg .x31 (by decide),ll.reg .x31 (by decide)]
      exact eq.guard
    intro z
    have zero : s.getReg .x31 = 0 := (ll.reg .x31 (by decide)).symm.trans z
    exact ⟨run.current.value.radix, allKeep.bufferEq (eq.child zero).2 (width_max _ _)⟩

#print axioms HighKeep.bufferEq
#print axioms oneColumn
end Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
end
