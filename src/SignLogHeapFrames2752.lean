import SignLogHeapLinks2752

/-! See docs/reduction/SignLogInstaller2752.md. -/
namespace Alias29.U2752.LogHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.PathWindow (slice slice_at slice_run Quiet)
open LowerFrames (choose w pc start atRow atTip atSave count count_le addr base addr_nat cut bias leaf header links nextPC
  position origin level checkDepth newDepth scratch clobber seekPC length length_eq init seek low high)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {s t : MachineState} {j : Nat} {l : Layer}

def lists (l : Layer) : Nat → Word
  | 0 => 0xc0000
  | j+1 => advance l j (lists l j)

private theorem check_exec (l : Layer) :
    symRun {} (part l 7 2) (pc l 7) 2 = some (checkDepth l) := by cases l <;> rfl

private theorem update_exec (l : Layer) :
    symRun {} (part l 9 2) (pc l 9) 2 = some (newDepth l) := by cases l <;> rfl

private theorem depth (hp : s.pc = pc l 7) (ix : s.getReg .x8 = w (j+1))
    (head : s.getReg .x13 = origin l j) (lev : s.getReg .x14 = level l j) :
    ∃ t k, Steps (block l) s k k t ∧ k ≤ 4 ∧ t.pc = pc l 11 ∧
      t.getReg .x13 = origin l (j+1) ∧ t.getReg .x14 = level l (j+1) ∧
      RegsPreserved [.x13,.x14,.x15] s t ∧ t.mem = s.mem := by
  let v := (checkDepth l).toState s
  have start : Steps (block l) s 2 2 v :=
    symRun_sound (check_exec l) (here l 7 2 (by cases l <;> decide)) s hp True.intro
  have vp : v.pc = if w (j+1) = origin l j <<< (1 : Nat) then pc l 9 else pc l 11 := by
    change (if s.getReg .x8 != (s.getReg .x13 <<< (1 : Nat)) then pc l 11 else pc l 9) = _
    rw [ix,head]
    simp only [bne_iff_ne]
    split_ifs <;> first | rfl | contradiction
  by_cases cross : w (j+1) = origin l j <<< (1 : Nat)
  · rw [if_pos cross] at vp
    unfold origin at cross
    have run : Steps (block l) v 2 2 ((newDepth l).toState v) :=
      symRun_sound (update_exec l) (here l 9 2 (by cases l <;> decide)) v vp True.intro
    refine ⟨_,_,start.trans run,by decide,rfl,?_,?_,?_,rfl⟩
    · change s.getReg .x13 <<< (1 : Nat) = _
      rw [head]
      simp only [origin,position,if_pos cross]
    · change s.getReg .x14 + (-1#64) = _
      rw [lev]
      simp only [level,position,if_pos cross]
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
  · rw [if_neg cross] at vp
    unfold origin at cross
    refine ⟨_,_,start,by decide,vp,?_,?_,
      SymState.regsPreserved (st := (checkDepth l).st) rfl s _,rfl⟩
    · simp only [origin,position,if_neg cross]
      exact head
    · simp only [level,position,if_neg cross]
      exact lev

structure Cursor (l : Layer) (j : Nat) (s : MachineState) : Prop where
  atPC : s.pc = nextPC l (j+1)
  frame : s.getReg .x4 = addr (j+1)
  index : s.getReg .x8 = w (j+1)
  list : s.getReg .x9 = lists l (j+1)
  head : s.getReg .x13 = origin l j
  height : s.getReg .x14 = level l j

def field (l : Layer) (j : Nat) (off old : Word) := word l j (lists l j) (origin l j) (level l j) off old

theorem iteration (cur : Cursor l j s) (hj : j+1 < count l) :
    ∃ t k c, Steps (block l) s k c t ∧ k ≤ c ∧ c ≤ 74 ∧ Cursor l (j+1) t ∧
      RegsPreserved scratch s t ∧
      ∀ off, t.getMem (addr (j+1) + off) =
        field l (j+1) off (s.getMem (addr (j+1) + off)) := by
  have hp := cur.atPC
  rw [nextPC,if_pos (by omega)] at hp
  obtain ⟨u,d,dep,lc,up,head,lev,ur,um⟩ := depth hp cur.index cur.head cur.height
  have ui := (ur .x8 (by decide)).trans cur.index
  obtain ⟨v,b,row,bc,vp,m,cap,vr,vm⟩ := rows l u up (j+1) (by omega) hj ui
  have bound : choose l 24 28 24 ≤ 28 := by cases l <;> decide
  have same (r : Reg) (hr : r ∉ [.x13,.x14,.x15,.x16,.x17,.x18]) : v.getReg r = s.getReg r :=
    (vr r (by simp at hr ⊢; tauto)).trans (ur r (by simp at hr ⊢; tauto))
  obtain ⟨t,k,c,run,kc,cc,tp,base,ix,ptr,tr,tm⟩ :=
    installRow vp (by omega : j+1 < count l) ((same .x4 (by decide)).trans cur.frame)
      ((same .x8 (by decide)).trans cur.index) ((same .x9 (by decide)).trans cur.list)
      ((vr .x13 (by decide)).trans head) ((vr .x14 (by decide)).trans lev) m cap
  refine ⟨t,_,_,dep.trans (row.trans run),by omega,by omega,
    ⟨tp,base,ix,?_,(tr .x13 (by decide)).trans ((vr .x13 (by decide)).trans head),
      (tr .x14 (by decide)).trans ((vr .x14 (by decide)).trans lev)⟩,?_,?_⟩
  · rw [lists]
    exact ptr
  · intro r hr
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (tr r (by simp; tauto)).trans (same r (by simp; tauto))
  · intro off
    rw [tm,field]
    simp only [MachineState.getMem,vm,um]

private theorem unchanged (j : Nat) (off old : Word) (ho : 64 ≤ off.toNat) :
    field l j off old = old := by
  unfold field word links common
  have ne (k : Word) (hk : k.toNat < 64) : off ≠ k := by rintro rfl; omega
  simp only [if_neg (ne 0#64 (by decide)), if_neg (ne 8#64 (by decide)),
    if_neg (ne 16#64 (by decide)), if_neg (ne 24#64 (by decide)), if_neg (ne 32#64 (by decide)),
    if_neg (ne 40#64 (by decide)), if_neg (ne 48#64 (by decide)), if_neg (ne 56#64 (by decide)),
    ite_self]

private theorem frame (hj : j < 1984)
    (mem : ∀ off, t.getMem (addr j + off) = field l j off (s.getMem (addr j + off)))
    (a : Word) (outside : a.toNat < base j ∨ base (j+1) ≤ a.toNat) :
    t.getMem a = s.getMem a := by
  let off := a - addr j
  have eq : a = addr j + off := by
    unfold off
    rw [BitVec.add_comm,BitVec.sub_add_cancel]
  have ho : 64 ≤ off.toNat := by
    by_contra! small
    have he := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add,addr_nat (by omega)] at he
    unfold base at outside he
    omega
  rw [eq,mem,unchanged _ _ _ ho]

private theorem loc {i : Nat} (hi : i < 1984) (off : Word) (ho : off.toNat < 64) :
    base i ≤ (addr i + off).toNat ∧ (addr i + off).toNat < base (i+1) := by
  rw [BitVec.toNat_add,addr_nat (by omega)]
  unfold base
  omega

/-- Only the 64-byte frame interval can change. Every doubleword
within the interval is specified, including each unwritten half. -/
structure Heap (l : Layer) (j : Nat) (s t : MachineState) : Prop where
  outside : ∀ a : Word, (a.toNat < base 1 ∨ base (j+1) ≤ a.toNat) → t.getMem a = s.getMem a
  fieldAt : ∀ i, 1 ≤ i → i ≤ j → ∀ off : Word, off.toNat < 64 →
    t.getMem (addr i + off) = field l i off (s.getMem (addr i + off))

private theorem loop (start : Cursor l 0 s) (hj : j < count l) :
    ∃ t k c, Steps (block l) s k c t ∧ k ≤ c ∧ c ≤ 74*j ∧ Cursor l j t ∧
      RegsPreserved scratch s t ∧ Heap l j s t := by
  have bound := count_le l
  induction j with
  | zero =>
    exact ⟨s,0,0,.refl _,le_rfl,le_rfl,start,.refl _ _,fun _ _ => rfl,
      fun i hi h _ _ => by omega⟩
  | succ j ih =>
    obtain ⟨u,k,c,run,kc,cc,cur,regs,heap⟩ := ih (by omega)
    obtain ⟨v,b,d,step,ld,dc,next,keep,mem⟩ := iteration cur hj
    have outside := frame (by omega : j+1 < 1984) mem
    refine ⟨_,_,_,run.trans step,by omega,by omega,next,
      fun r hr => (keep r hr).trans (regs r hr),?_,?_⟩
    · intro a ha
      unfold base at ha
      rw [outside _ (by unfold base; omega), heap.outside _ (by unfold base; omega)]
    · intro i lo hi off ho
      have range := loc (by omega : i < 1984) off ho
      by_cases current : i = j+1
      · subst i
        rw [mem,heap.outside _ (.inr range.1)]
      · unfold base at range
        rw [outside _ (by unfold base; omega),heap.fieldAt i lo (by omega) off ho]

/-- The first seek starts at the root with batch mode off. -/
structure Exit (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = seekPC l
  root : t.getReg .x4 = 0x92040
  start : t.getReg .x6 = 0x92040
  batch : t.getReg .x7 = 0
  cursor : t.getReg .x9 = lists l (count l)
  saved : t.getReg .x26 = 0
  radix : t.getReg .x27 = 131
  last : t.getReg .x28 = addr (length l)
  kept : RegsPreserved clobber s t
  heap : Heap l (length l) s t

private theorem init_exec (l : Layer) :
    symRun {} (part l 0 7) (pc l 0) 7 = some (init l) := by
  cases l
  · exact LowerFrames.begin2
  · exact LowerFrames.begin1
  · exact LowerFrames.begin0

private theorem seek_exec (l : Layer) :
    symRun {} (part l (atSave l+5) 6) (pc l (atSave l+5)) 6 = some (seek l) := by
  cases l
  · exact LowerFrames.seek2
  · exact LowerFrames.seek1
  · exact LowerFrames.seek0

theorem run (hp : s.pc = start l) :
    ∃ t k c, Steps (block l) s k c t ∧ k ≤ c ∧ c ≤ 13 + 74 * length l ∧ Exit l s t := by
  let u := (init l).toState s
  have start : Steps (block l) s 7 7 u := by
    have ok : (init l).obligs s := by cases l <;> trivial
    have hp' : s.pc = pc l 0 := by rw [hp]; cases l <;> rfl
    have h := symRun_sound (init_exec l) (here l 0 7 (by cases l <;> decide)) s hp' ok
    cases l <;> exact h
  have cur : Cursor l 0 u := by cases l <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨v,k,c,steps,kc,cc,done,kept,heap⟩ := loop cur (j := length l) (by cases l <;> decide)
  have vp := done.atPC
  rw [length_eq,nextPC,if_neg (Nat.lt_irrefl _)] at vp
  have last : Steps (block l) v 6 6 ((seek l).toState v) := by
    have ok : (seek l).obligs v := by cases l <;> trivial
    have h := symRun_sound (seek_exec l) (here l _ _ (by cases l <;> decide)) v vp ok
    cases l <;> exact h
  have root : v.getReg .x6 = 0x92040 :=
    (kept .x6 (by decide)).trans (by cases l <;> rfl)
  have ptr := done.list
  rw [length_eq] at ptr
  have pre : u.mem = s.mem := by cases l <;> rfl
  have post : ((seek l).toState v).mem = v.mem := by cases l <;> rfl
  refine ⟨_,_,_,start.trans (steps.trans last),by omega,by omega,by cases l <;> rfl,
    by cases l <;> exact root,by cases l <;> exact root,by cases l <;> rfl,?_,
    by cases l <;> rfl,by cases l <;> rfl,by cases l <;> rfl,?_,?_,?_⟩
  · exact (show ((seek l).toState v).getReg .x9 = v.getReg .x9 from by cases l <;> rfl).trans ptr
  · intro r hr
    have h : r ∉ scratch := fun m => hr (List.mem_append_left _ m)
    exact (SymState.regsPreserved (st := (seek l).st) (clob := clobber) (by cases l <;> rfl)
      v _ r hr).trans ((kept r h).trans (SymState.regsPreserved (st := (init l).st)
        (clob := clobber) (by cases l <;> rfl) s _ r hr))
  · intro a ha
    simpa only [MachineState.getMem,pre,post] using heap.outside a ha
  · intro i lo hi off ho
    simpa only [MachineState.getMem,pre,post] using heap.fieldAt i lo hi off ho

theorem install {im : Image} {cut : MachineState → Prop}
    (code : CodeAt im (start l) (words l)) (hp : s.pc = start l)
    (clear : ∀ u : MachineState, (start l).toNat ≤ u.pc.toNat →
      u.pc.toNat < (start l).toNat + 4 * (words l).length → ¬ cut u) :
    ∃ t k c, Steps im s k c t ∧ Quiet im cut s t k ∧ k ≤ c ∧
      c ≤ 13 + 74 * length l ∧ Exit l s t := by
  obtain ⟨t,k,c,steps,hk,hc,exit⟩ := run hp
  obtain ⟨actual,quiet⟩ := slice_run code clear steps
  exact ⟨t,k,c,actual,quiet,hk,hc,exit⟩

end Alias29.U2752.LogHeap
