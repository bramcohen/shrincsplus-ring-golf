import SignLogRingTwinFirst2752
import SignLogRingCopy2752
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (source)

theorem at_source (r : Site d j i n s) :
    s.getReg .x20 = source (w (buffer j)) i := by
  rw [r.dst,source,w_shl,w_add,show i*2^5 = 32*i by omega]

theorem saving (h : Hash) (hp : s.pc = pc 203) (r : Site d j i n s) (hi : i < width d j) :
    Charge h s (save.res.toState s) 0 6 ∧
    (save.res.toState s).pc = (if i+1 < width d j then pc 91 else pc 209) ∧
    Site d j (i+1) n (save.res.toState s) ∧ Frame s (save.res.toState s) := by
  have room : Room (s.getReg .x20) := by
    rw [at_source r]
    exact source_ok (buffer_ok _) (lt_of_lt_of_le hi (width_max d j))
  have a := symRun_sound save (here 203 6 (by decide)) s hp (by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' first | apply And.intro | exact room.valid _ (by decide) (by decide))
  obtain ⟨t,run,pt,site,frame,_⟩ := commit hp r hi
  have endAt : t = save.res.toState s := Row2.LogCharge.same_end run a
  subst t
  exact ⟨Charge.steps h run (by rw [hp];decide) (by rw [hp];decide) (by decide),pt,site,frame⟩

theorem saved (l : Site d j i n s) (r : Site d j i n t) (eq : Value s t) :
    Retain s t (save.res.toState s) (save.res.toState t) ∧
    ∀ a, Lane (source (w (buffer j)) i) a → Agree (save.res.toState s) (save.res.toState t) a := by
  have mem (x : MachineState) (a : Word) :
      (save.res.toState x).getMem a = painted x (x.getReg .x20) a := rfl
  constructor
  · intro a _ old
    unfold Agree at old ⊢
    rw [mem,mem,at_source l,at_source r,painted,painted,eq.high,eq.mid,eq.low,old]
  · intro a lane
    unfold Agree
    rw [mem,mem,at_source l,at_source r,painted,painted,eq.high,eq.mid,eq.low]
    unfold Lane at lane
    split_ifs <;> first | rfl | tauto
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

open LogCharge (source)

structure Advanced (h : Hash) (d j i n : ℕ) (s t u v : MachineState) : Prop where
  left : Charge h s u (1+n) (70+37*n)
  right : Charge h t v (1+n) (70+37*n)
  pc : u.pc = if i+1 < width d j then RingRows.pc 91 else RingRows.pc 209
  other : v.pc = if i+1 < width d j then RingRows.pc 91 else RingRows.pc 209
  l : Site d j (i+1) n u
  r : Site d j (i+1) n v
  frame : Frame s u
  frame' : Frame t v
  eq : Aligned d j u v
  keep : Retain s t u v
  want : u.getReg .x29 = s.getReg .x29
  guard : u.getReg .x31 = s.getReg .x31
  radix : v.getReg .x3 = u.getReg .x3
  write : ∀ a, Lane (source (w (buffer j)) i) a → Agree u v a
  hit : ∀ k, k ≤ n → ∀ a, Hit s (initial i j) k a → Agree u v a

theorem path_room (r : Site d j i n s) (hj : j ≤ 45) : Room (s.getReg .x30) := by
  rw [r.path]
  simp only [Room,slot,w,BitVec.toNat_ofNat]
  omega

theorem column (h : Hash) (l : Site d j i n s) (r : Site d j i n t)
    (x : s.pc = pc 91) (y : t.pc = pc 91) (eq : Aligned d j s t)
    (hi : i < width d j) (hj : j ≤ 45) : ∃ u v, Advanced h d j i n s t u v := by
  obtain ⟨a,c,beg⟩ := launch h l r x y eq hi
  have fit : initial i j + 256*n < 2^64 := by
    have := width_max d j
    have := l.bound
    unfold initial
    omega
  obtain ⟨e,f,run⟩ := chain h beg.cur beg.pc beg.other (beg.l.port l.port) (beg.r.port r.port)
    (path_room (l.keep beg.l) hj) fit beg.base beg.serial
  have ll := beg.l.trans run.l
  have rr := beg.r.trans run.r
  obtain ⟨lu,pu,site,frame⟩ := saving h run.pc (l.keep ll) hi
  obtain ⟨rv,pv,other,frame'⟩ := saving h run.other (r.keep rr) hi
  obtain ⟨keep,write⟩ := saved (l.keep ll) (r.keep rr) run.current.value
  have allKeep := (beg.keep.trans run.keep).trans keep
  refine ⟨_,_,((beg.left.trans run.left).trans lu).weaken (by omega),
    ((beg.right.trans run.right).trans rv).weaken (by omega),pu,pv,site,other,
    ll.mem.trans frame,rr.mem.trans frame',?_,allKeep,ll.reg .x29 (by decide),
    ll.reg .x31 (by decide),run.current.value.radix,write,?_⟩
  · refine ⟨run.current.common.move frame frame',run.current.want,run.current.guard,?_⟩
    intro z
    have zero : s.getReg .x31 = 0 := (ll.reg .x31 (by decide)).symm.trans z
    exact ⟨run.current.value.radix, (eq.child zero).2.move allKeep (buffer_ok _) (width_max _ _)⟩
  · intro k hk a hit
    exact keep a (hit.large (path_room l hj)) (run.written k hk a (hit.move beg.l))
end
end Alias29.U2752.Signer.Scan.RingRows.Twin
