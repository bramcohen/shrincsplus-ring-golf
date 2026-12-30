import R9aDeepSerial2752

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

structure AlignedAt (d j : ℕ) (s t : MachineState) : Prop where
  common : Fixed s t
  guard : t.getReg .x31 = 0 ↔ s.getReg .x31 = 0
  child : s.getReg .x31 = 0 → t.getReg .x3 = s.getReg .x3 ∧
    BufferEq (w (buffer (j+1))) (width d (j+1)) s t

structure Begun (h : Hash) (s t u v : MachineState) (b n : ℕ) : Prop where
  left : Charge h s u 1 54
  right : Charge h t v 1 54
  l : Hold s u
  r : Hold t v
  pc : u.pc = RingRows.pc 193
  other : v.pc = RingRows.pc 193
  base : u.getReg .x4 = w b
  serial : u.getReg .x28 = w (b+256*n)
  cur : Running u v
  keep : HighKeep s t u v

theorem AlignedAt.current (eq : AlignedAt d j s t)
    (a : Hold s u) (c : Hold t v) (value : Value u v)
    (base : v.getReg .x4 = u.getReg .x4) (serial : v.getReg .x28 = u.getReg .x28) :
    Running u v :=
  ⟨eq.common.move a.mem c.mem,value,base,serial⟩

theorem firstCall (h : Hash) (l : Site d j i n s) (r : Site d j i n t)
    (x : s.pc = pc 91) (y : t.pc = pc 91) (eq : AlignedAt d j s t) (hi : i < width d j) :
    ∃ u v, Begun h s t u v (initial i j) n ∧
      Preserves s u ∧ Preserves t v ∧ (ColumnInput d j s → SerialBound j n u) ∧
      (ColumnInput d j t → SerialBound j n v) := by
  obtain ⟨a,f,p,base⟩ := begin_column h l x
  obtain ⟨c,g,q,other⟩ := begin_column h r y
  let m := enter.res.toState s
  let z := enter.res.toState t
  simp only [eq.guard] at q
  have first : Retain s t m z := kept rfl rfl
  have choice := l.choice
  split at choice
  next zero =>
    rw [if_pos zero] at p q
    have sm := lt_of_lt_of_le hi (width_max d j)
    have ls := l.keep f
    have rs := r.keep g
    obtain ⟨u,k,iu,ku,pu,bu,su,fu,mu⟩ := LogCharge.children_exact p ls.limit
      (by rw [ls.src]; exact buffer_ok _) sm ls.index
    obtain ⟨v,o,iv,ov,pv,bv,sv,gv,mv⟩ := LogCharge.children_exact q rs.limit
      (by rw [rs.src]; exact buffer_ok _) sm rs.index
    obtain ⟨rad,data⟩ := eq.child zero
    have vals := gathered mu mv (rs.src.trans ls.src.symm) rad
      (by rw [ls.src]; exact data) hi
    have cap := rs.choice
    rw [if_pos (show z.getReg .x31 = 0 from eq.guard.mpr zero)] at cap
    have tag : u.getReg .x28 = w (initial i j+256*n) := by
      rw [su,base,show m.getReg .x24 = w (256*n) from choice,w_add]
    have tag' : v.getReg .x28 = u.getReg .x28 := by
      rw [sv,other,cap,w_add,tag]
    have left := f.trans fu
    have right := g.trans gv
    obtain ⟨w₁,w₂,call,lr,rrad⟩ := pairCall h (left.port l.port) (right.port r.port) pu pv
      (eq.common.move left.mem right.mem) tag' vals.toValue vals.r16 vals.r17 vals.r18
    have lu := Charge.steps h iu (by rw [p]; decide) (by rw [p]; decide) (by omega)
    have rv := Charge.steps h iv (by rw [q]; decide) (by rw [q]; decide) (by omega)
    have ll := left.trans call.l.toHold
    have rr := right.trans call.r.toHold
    refine ⟨_,_,⟨((a.trans lu).trans call.left).weaken (by omega),
      ((c.trans rv).trans call.right).weaken (by omega),ll,rr,call.l.next,call.r.next,
      call.l.base.trans (bu.trans base),call.l.tag.trans tag,
      eq.current ll rr call.value ?_ (call.r.tag.trans call.l.tag.symm),
      highKeep ((first.trans (kept mu.mem mv.mem)).trans call.kept)⟩,
      Preserves.frame (fun a ha _ => (call.frame a (by omega)).trans (congrFun mu.mem a)),
      Preserves.frame (fun a ha _ => (call.other a (by omega)).trans (congrFun mv.mem a)),
      fun cond => lr j n (mu.radix.trans (cond.pair zero)),
      fun cond => rrad j n (mv.radix.trans (cond.pair (eq.guard.mpr zero)))⟩
    rw [call.r.base,bv,other,call.l.base,bu,base]
  next nz =>
    obtain ⟨u,v,call,lr,rrad⟩ := seedCall h (f.port l.port) (g.port r.port)
      (p.trans (if_neg nz)) (q.trans (if_neg nz)) (eq.common.move f.mem g.mem)
      (other.trans base.symm)
    have ll := f.trans call.l.toHold
    have rr := g.trans call.r.toHold
    refine ⟨_,_,⟨(a.trans call.left).weaken (by decide),(c.trans call.right).weaken (by decide),
      ll,rr,call.l.next,call.r.next,call.l.base.trans base,?_,
      eq.current ll rr call.value ?_ (call.r.tag.trans call.l.tag.symm),highKeep (first.trans call.kept)⟩,
      Preserves.frame (fun a ha _ => call.frame a (by omega)),
      Preserves.frame (fun a ha _ => call.other a (by omega)),?_,?_⟩
    · rw [call.l.tag,base,w_add,choice]
    · rw [call.r.base,other,call.l.base,base]
    · intro cond
      rw [cond.seed nz,choice]
      exact lr
    · intro cond
      rw [cond.seed (fun e => nz (eq.guard.mp e)),choice]
      exact rrad

#print axioms AlignedAt.current
#print axioms firstCall
end Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
end
