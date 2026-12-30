import SignLogRingTwinLoad2752

/-! Pair the seed or child call before entering the serial chain.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

def initial (i j : ℕ) := i*2^14 + (j*2^26 + 256)

structure Aligned (d j : ℕ) (s t : MachineState) : Prop where
  common : Common s t
  want : t.getReg .x29 = s.getReg .x29
  guard : t.getReg .x31 = s.getReg .x31
  child : s.getReg .x31 = 0 → t.getReg .x3 = s.getReg .x3 ∧
    BufferEq (w (buffer (j+1))) (width d (j+1)) s t

structure Launched (h : Hash) (s t u v : MachineState) (b n : ℕ) : Prop where
  left : Charge h s u 1 54
  right : Charge h t v 1 54
  l : Hold s u
  r : Hold t v
  pc : u.pc = RingRows.pc 193
  other : v.pc = RingRows.pc 193
  base : u.getReg .x4 = w b
  serial : u.getReg .x28 = w (b+256*n)
  cur : Current u v
  keep : Retain s t u v

theorem kept (l : u.mem = s.mem) (r : v.mem = t.mem) : Retain s t u v :=
  fun a _ e => (congrFun r a).trans (Eq.trans e (congrFun l a).symm)

theorem Both.kept {h : Hash} {tag : Word} {cost : ℕ} (call : Both h s t u v tag cost) :
    Retain s t u v :=
  fun a ha e => (call.other a ha).trans (Eq.trans e (call.frame a ha).symm)

theorem Aligned.current (eq : Aligned d j s t) (l : Site d j i n s) (r : Site d j i n t)
    (a : Hold s u) (c : Hold t v) (value : Value u v)
    (base : v.getReg .x4 = u.getReg .x4) (serial : v.getReg .x28 = u.getReg .x28) :
    Current u v :=
  ⟨eq.common.move a.mem c.mem,value,base,serial,
    (r.keep c).path.trans (l.keep a).path.symm,
    (c.reg _ (by decide)).trans (eq.want.trans (a.reg _ (by decide)).symm),
    (c.reg _ (by decide)).trans (eq.guard.trans (a.reg _ (by decide)).symm)⟩

theorem begin_column (h : Hash) (l : Site d j i n s) (x : s.pc = pc 91) :
    Charge h s (enter.res.toState s) 0 3 ∧ Hold s (enter.res.toState s) ∧
    (enter.res.toState s).pc = (if s.getReg .x31 = 0 then pc 119 else pc 94) ∧
    (enter.res.toState s).getReg .x4 = w (initial i j) := by
  have a := symRun_sound enter (here 91 3 (by decide)) s x True.intro
  refine ⟨Charge.steps (n := 3) h a (by rw [x];decide) (by rw [x];decide) (by decide),
    ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,?_,?_⟩
  · change (if s.getReg .x31 == 0 then pc 119 else pc 94) = _
    simp only [beq_iff_eq]
  · change (s.getReg .x22 <<< (14:Nat)) + s.getReg .x27 = _
    rw [l.index,l.base,factor,w_shl,w_add,initial]

theorem launch (h : Hash) (l : Site d j i n s) (r : Site d j i n t)
    (x : s.pc = pc 91) (y : t.pc = pc 91) (eq : Aligned d j s t) (hi : i < width d j) :
    ∃ u v, Launched h s t u v (initial i j) n := by
  obtain ⟨a,f,p,base⟩ := begin_column h l x
  obtain ⟨c,g,q,other⟩ := begin_column h r y
  let m := enter.res.toState s
  let z := enter.res.toState t
  rw [eq.guard] at q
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
    rw [if_pos (show z.getReg .x31 = 0 from eq.guard.trans zero)] at cap
    have tag : u.getReg .x28 = w (initial i j+256*n) := by
      rw [su,base,show m.getReg .x24 = w (256*n) from choice,w_add]
    have tag' : v.getReg .x28 = u.getReg .x28 := by
      rw [sv,other,cap,w_add,tag]
    have left := f.trans fu
    have right := g.trans gv
    obtain ⟨w₁,w₂,call⟩ := pairs h (left.port l.port) (right.port r.port) pu pv
      (eq.common.move left.mem right.mem) tag' vals.toValue vals.r16 vals.r17 vals.r18
    have lu := Charge.steps h iu (by rw [p]; decide) (by rw [p]; decide) (by omega)
    have rv := Charge.steps h iv (by rw [q]; decide) (by rw [q]; decide) (by omega)
    have ll := left.trans call.l.toHold
    have rr := right.trans call.r.toHold
    refine ⟨_,_,((a.trans lu).trans call.left).weaken (by omega),
      ((c.trans rv).trans call.right).weaken (by omega),ll,rr,call.l.next,call.r.next,
      call.l.base.trans (bu.trans base),call.l.tag.trans tag,
      eq.current l r ll rr call.value ?_ (call.r.tag.trans call.l.tag.symm),
      (first.trans (kept mu.mem mv.mem)).trans call.kept⟩
    rw [call.r.base,bv,other,call.l.base,bu,base]
  next nz =>
    obtain ⟨u,v,call⟩ := seeds h (f.port l.port) (g.port r.port)
      (p.trans (if_neg nz)) (q.trans (if_neg nz)) (eq.common.move f.mem g.mem)
      (other.trans base.symm)
    have ll := f.trans call.l.toHold
    have rr := g.trans call.r.toHold
    refine ⟨_,_,(a.trans call.left).weaken (by decide),(c.trans call.right).weaken (by decide),
      ll,rr,call.l.next,call.r.next,call.l.base.trans base,?_,
      eq.current l r ll rr call.value ?_ (call.r.tag.trans call.l.tag.symm),first.trans call.kept⟩
    · rw [call.l.tag,base,w_add,choice]
    · rw [call.r.base,other,call.l.base,base]

#print axioms kept
#print axioms Both.kept
#print axioms Aligned.current
#print axioms begin_column
#print axioms launch
end Alias29.U2752.Signer.Scan.RingRows.Twin
