import SignLogRingTwinTurn2752
import SignRingColumns2752
import SignLogRingLaunch2752
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

def Hit (s : MachineState) (b k : ℕ) (a : Word) : Prop :=
  (w (b+256*k) = s.getReg .x29 ∧ Lane (s.getReg .x30) a) ∨
  (w (b+256*k) = s.getReg .x31 ∧ Lane 8192 a)

structure Matched (h : Hash) (s t u v : MachineState) (b n : ℕ) : Prop where
  left : Charge h s u n (10+37*n)
  right : Charge h t v n (10+37*n)
  pc : u.pc = RingRows.pc 203
  other : v.pc = RingRows.pc 203
  l : Hold s u
  r : Hold t v
  current : Current u v
  keep : Retain s t u v
  written : ∀ k, k ≤ n → ∀ a, Hit s b k a → Agree u v a

variable {s t u v : MachineState} {b k n : ℕ} {a : Word}

theorem Hit.move (hit : Hit s b k a) (hold : Hold s u) : Hit u b k a := by
  rw [Hit,hold.reg .x29 (by decide),hold.reg .x30 (by decide),hold.reg .x31 (by decide)]
  exact hit

theorem Hit.large (hit : Hit s b k a) (room : Room (s.getReg .x30)) : 4192 ≤ a.toNat := by
  rcases hit with ⟨_,p⟩|⟨_,p⟩
  · exact p.large room
  · exact p.large (by unfold Room; decide)

theorem chain (h : Hash) (cur : Current s t) (ps : s.pc = pc 193) (pt : t.pc = pc 193)
    (l : Port s) (r : Port t) (room : Room (s.getReg .x30))
    (fit : b + 256*n < 2^64) (x : s.getReg .x4 = w b) (y : s.getReg .x28 = w (b+256*n)) :
    ∃ u v, Matched h s t u v b n := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    obtain ⟨u,lu,first⟩ := turn h ps room
    obtain ⟨v,rv,second⟩ := turn h pt (by rw [cur.pointer]; exact room)
    obtain ⟨next,keep,save,guard⟩ := cur.turn_pair room first second
    have written (a : Word) (hit : Hit s b n a) : Agree u v a := by
      rcases hit with ⟨e,p⟩|⟨e,p⟩
      · exact save (y.trans e) a p
      · exact guard (y.trans e) a p
    have dest : u.pc = if 0 < n then pc 168 else pc 203 := by
      rw [first.next,x,y,BitVec.ult,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt fit]
      simp only [decide_eq_true_eq]
      split <;> split <;> first | rfl | omega
    have same : v.pc = u.pc := by rw [second.next,first.next,cur.base,cur.serial]
    cases n with
    | zero =>
      have endpc := dest.trans (if_neg (by decide))
      refine ⟨u,v,lu,rv,endpc,same.trans endpc,first.toHold,second.toHold,next,keep,?_⟩
      intro k hk
      rw [show k = 0 by omega]
      exact written
    | succ n =>
      have step := dest.trans (if_pos (by omega))
      obtain ⟨i,j,call⟩ := links h (first.port l) (second.port r) step (same.trans step)
        next.common next.serial next.value
      have li := first.toHold.trans call.l.toHold
      have rj := second.toHold.trans call.r.toHold
      have front := next.move call.l.toHold call.r.toHold call.value
        (call.r.base.trans (next.base.trans call.l.base.symm)) (call.r.tag.trans call.l.tag.symm)
      have serial : i.getReg .x28 = w (b+256*n) := by
        rw [call.l.tag,first.serial,y]
        change w _ - w 256 = _
        rw [w,w,bv_ofNat_sub (by omega) fit]
        congr 1
      obtain ⟨z,q,out⟩ := ih n (by omega) front call.l.next call.r.next (li.port l) (rj.port r)
        (by rw [li.reg .x30 (by decide)]; exact room) (by omega)
        (call.l.base.trans (first.base.trans x)) serial
      have across : Retain u v i j := fun a ha eq =>
        (call.other a ha).trans (Eq.trans eq (call.frame a ha).symm)
      have tail := across.trans out.keep
      have left := (lu.trans call.left).trans out.left
      have right := (rv.trans call.right).trans out.right
      rw [show 0+1+n = n+1 by omega] at left right
      refine ⟨z,q,left.weaken (by omega),right.weaken (by omega),out.pc,out.other,
        li.trans out.l,rj.trans out.r,out.current,keep.trans tail,?_⟩
      intro k hk a hit
      by_cases last : k = n+1
      · subst k
        exact tail a (hit.large room) (written a hit)
      · exact out.written k (by omega) a (hit.move li)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open LogCharge (Gathered source)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def BufferEq (p : Word) (n : ℕ) (s t : MachineState) : Prop :=
  ∀ i, i < n → ∀ a, Lane (source p i) a → Agree s t a

variable {s t u v : MachineState} {i j d n : ℕ} {p : Word}

theorem source_ok (base : Buffer p) (hi : i < 2049) : Room (source p i) := base.room hi

theorem BufferEq.move (old : BufferEq p n s t) (keep : Retain s t u v)
    (base : Buffer p) (size : n ≤ 2049) : BufferEq p n u v :=
  fun i hi a lane => keep a (lane.large (source_ok base (by omega))) (old i hi a lane)

theorem indices (hi : i < width d j) :
    2*i%2049 < width d (j+1) ∧ (2*i+1)%2049 < width d (j+1) := by
  unfold width at hi ⊢
  rw [show d+(j+1)+1 = (d+j+1)+1 by omega,pow_succ]
  have bound := (lt_min_iff.mp hi).1
  exact ⟨lt_min (lt_of_le_of_lt (Nat.mod_le _ _) (by omega)) (Nat.mod_lt _ (by decide)),
    lt_min (lt_of_le_of_lt (Nat.mod_le _ _) (by omega)) (Nat.mod_lt _ (by decide))⟩

structure Children (s t : MachineState) : Prop extends Value s t where
  r16 : t.getReg .x16 = s.getReg .x16
  r17 : t.getReg .x17 = s.getReg .x17
  r18 : t.getReg .x18 = s.getReg .x18

theorem gathered (l : Gathered i s u) (r : Gathered i t v)
    (src : t.getReg .x19 = s.getReg .x19) (rad : t.getReg .x3 = s.getReg .x3)
    (data : BufferEq (s.getReg .x19) (width d (j+1)) s t) (hi : i < width d j) :
    Children u v := by
  obtain ⟨a,b⟩ := indices hi
  refine ⟨⟨?_,?_,?_,r.radix.trans (rad.trans l.radix.symm)⟩,?_,?_,?_⟩
  · rw [r.r13,l.r13,src]
    exact data _ a _ (.inl (BitVec.add_zero _).symm)
  · rw [r.r14,l.r14,src]
    exact data _ a _ (.inr (.inl rfl))
  · rw [r.r15,l.r15,src]
    exact data _ a _ (.inr (.inr rfl))
  · rw [r.r16,l.r16,src]
    exact data _ b _ (.inl (BitVec.add_zero _).symm)
  · rw [r.r17,l.r17,src]
    exact data _ b _ (.inr (.inl rfl))
  · rw [r.r18,l.r18,src]
    exact data _ b _ (.inr (.inr rfl))
end
section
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
end
end Alias29.U2752.Signer.Scan.RingRows.Twin
