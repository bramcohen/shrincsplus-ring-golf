import SignLogHeapRows2752

namespace Alias29.U2752.LogHeap
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w pc atRow atTip count count_le addr low high aligned valid put cut tip short leaf)
variable {s t : MachineState} {l : Layer} {j : Nat} {p first level : Word}

def limit (l : Layer) (j : Nat) (p : Word) := p + (w (capacity l j) <<< (5 : Nat))
def output (l : Layer) (j : Nat) (p : Word) := limit l j p + (w (capacity l j) <<< (5 : Nat))
def stop (l : Layer) (j : Nat) (p : Word) := output l j p + (w (capacity l j) <<< (2 : Nat))
def advance (l : Layer) (j : Nat) (p : Word) := stop l j p + (w (capacity l j) <<< (2 : Nat))
def common (l : Layer) (j : Nat) (p off old : Word) : Word :=
  if off = 24#64 then 0
  else if off = 16#64 then high old (((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000)
  else if off = 56#64 then low old (stop l j p)
  else if off = 48#64 then high (low old (output l j p)) (output l j p)
  else if off = 8#64 then high (low old (limit l j p)) (w (modulus l j))
  else if off = 0#64 then high (low old p) p
  else old

private theorem put_exec (l : Layer) :
    symRun {} (part l (atRow l) 20) (pc l (atRow l)) 20 = some (put l) := by
  cases l <;> rfl

theorem put_mem (a : s.getReg .x4 = addr j) (ix : s.getReg .x8 = w j)
    (ptr : s.getReg .x9 = p) (m : s.getReg .x17 = w (modulus l j))
    (cap : s.getReg .x18 = w (capacity l j)) (off : Word) :
    ((put l).toState s).getMem (addr j + off) =
      common l j p off (s.getMem (addr j + off)) := by
  simp only [Result.toState_getMem,put,LowerFrames.install.res,memEval_cons,memEval_nil,Addr.eval,E.eval,
    BinOp.eval,a,ix,ptr,m,cap,BitVec.add_right_inj]
  unfold common
  split_ifs <;> first | rfl | (subst off; rfl) | (subst off; rw [BitVec.add_zero]; rfl)

theorem put_steps (hp : s.pc = pc l (atRow l)) (hj : j < count l) (a : s.getReg .x4 = addr j)
    (m : s.getReg .x17 = w (modulus l j)) :
    Steps (block l) s 20 20 ((put l).toState s) ∧
    ((put l).toState s).pc = if j < count l / 2 then pc l (atRow l+20) else pc l (atTip l) := by
  have h := hj.trans_le (count_le l)
  have ok : (put l).obligs s := by
    simp only [Result.obligs,put,LowerFrames.install.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,aligned h a,?_⟩
    all_goals exact valid h a _ _ (by decide) (by decide) (by decide)
  refine ⟨symRun_sound (put_exec l) (here l _ _ (by cases l <;> decide)) s hp ok,?_⟩
  change (if (s.getReg .x17 == 0) then pc l (atTip l) else pc l (atRow l+20)) = _
  simp only [m,beq_iff_eq,tip_test]
  split_ifs <;> first | rfl | omega

private theorem tip_exec (l : Layer) :
    symRun {} (part l (atTip l) 4) (pc l (atTip l)) 4 = some (tip l) := by
  cases l
  · exact LowerFrames.tip2
  · exact LowerFrames.tip1
  · exact LowerFrames.tip0

private theorem short_exec (l : Layer) :
    symRun {} (part l (atTip l+4) 1) (pc l (atTip l+4)) 1 = some (short l) := by
  cases l
  · exact LowerFrames.short2
  · exact LowerFrames.short1
  · exact LowerFrames.short0

theorem tip_position (hp : s.pc = pc l (atTip l)) (hj : j < 1984) (a : s.getReg .x4 = addr j)
    (ix : s.getReg .x8 = w j) (head : s.getReg .x13 = first) :
    ∃ t k, Steps (block l) s k k t ∧ k ≤ 5 ∧ t.pc = pc l (atTip l+5) ∧
      t.getReg .x19 = leaf l j first ∧ RegsPreserved [.x19,.x20] s t ∧
      ∀ off : Word, t.getMem (addr j + off) =
        if off = 16#64 then low (s.getMem (addr j + off)) 0 else s.getMem (addr j + off) := by
  let u := (tip l).toState s
  have ok : (tip l).obligs s := by
    cases l <;> exact ⟨aligned hj a,valid hj a 16 4 (by decide) (by decide) (by decide)⟩
  have run : Steps (block l) s 4 4 u := by
    have h := symRun_sound (tip_exec l) (here l _ _ (by cases l <;> decide)) s hp ok
    cases l <;> exact h
  have next : u.pc = if j < cut l then pc l (atTip l+4) else pc l (atTip l+5) := by
    have eq : u.pc = if !(s.getReg .x8).ult (w (cut l)) then pc l (atTip l+5) else pc l (atTip l+4) := by
      cases l <;> rfl
    have bound : cut l < 2^64 := by cases l <;> decide
    rw [eq,ix,BitVec.ult,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt bound]
    by_cases small : j < cut l <;> simp [small]
  have mem (off : Word) : u.getMem (addr j + off) =
      if off = 16#64 then low (s.getMem (addr j + off)) 0 else s.getMem (addr j + off) := by
    have same : u.mem = (LowerFrames.tip0.res.toState s).mem := by cases l <;> rfl
    rw [MachineState.getMem,same]
    change (LowerFrames.tip0.res.toState s).getMem _ = _
    simp only [Result.toState_getMem,LowerFrames.tip0.res,memEval_cons,memEval_nil,Addr.eval,E.eval,
      BinOp.eval,a,BitVec.add_right_inj]
    split_ifs <;> first | rfl | (subst off; rfl)
  by_cases small : j < cut l
  · rw [if_pos small] at next
    have last : Steps (block l) u 1 1 ((short l).toState u) := by
      have ok : (short l).obligs u := by cases l <;> trivial
      have h := symRun_sound (short_exec l) (here l _ _ (by cases l <;> decide)) u next ok
      cases l <;> exact h
    refine ⟨_,_,run.trans last,by decide,by cases l <;> rfl,?_,?_,?_⟩
    · rw [leaf,if_pos small,← ix]
      cases l <;> first | rfl | exact (BitVec.add_zero (s.getReg .x8)).symm
    · intro r hr
      cases l <;> cases r <;> first | exact absurd hr (by decide) | rfl
    · intro off
      exact (show ((short l).toState u).getMem (addr j + off) = u.getMem (addr j + off)
        by cases l <;> rfl).trans (mem off)
  · rw [if_neg small] at next
    refine ⟨_,_,run,by decide,next,?_,?_,mem⟩
    · rw [leaf,if_neg small,← ix,← head]
      cases l <;> rfl
    · cases l <;> exact SymState.regsPreserved (st := _) (by rfl) s _
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w pc atRow atTip atSave count count_le addr aligned valid header links base put parentNode triples closeRow nextPC)
variable {s : MachineState} {l : Layer} {j : Nat} {p first level : Word}

private theorem parent_exec (l : Layer) :
    symRun {} (part l (atRow l+20) (choose l 10 11 11)) (pc l (atRow l+20))
      (choose l 10 11 11) = some (parentNode l) := by
  cases l
  · exact LowerFrames.inner2
  · exact LowerFrames.inner1
  · exact LowerFrames.inner0

private theorem triples_exec (l : Layer) :
    symRun {} (part l (atTip l+5) (choose l 8 9 9)) (pc l (atTip l+5))
      (choose l 8 9 9) = some (triples l) := by
  cases l
  · exact LowerFrames.triples2
  · exact LowerFrames.triples1
  · exact LowerFrames.triples0

private theorem link_steps
    (hp : s.pc = if j < count l / 2 then pc l (atRow l+20) else pc l (atTip l)) (hj : j < 1984)
    (a : s.getReg .x4 = addr j) (ix : s.getReg .x8 = w j) (head : s.getReg .x13 = first)
    (lev : s.getReg .x14 = level) (ram : s.getReg .x20 = 0x92000) :
    ∃ t k c, Steps (block l) s k c t ∧ k ≤ c ∧ c ≤ 17 ∧ t.pc = pc l (atSave l) ∧
      t.getReg .x19 = header l j first level ∧ RegsPreserved [.x19,.x20,.x21] s t ∧
      ∀ off : Word, t.getMem (addr j + off) = links l j first off (s.getMem (addr j + off)) := by
  by_cases inner : j < count l / 2
  · rw [if_pos inner] at hp
    have ok : (parentNode l).obligs s := by
      cases l <;> exact ⟨aligned hj a,valid hj a 16 4 (by decide) (by decide) (by decide)⟩
    have run := symRun_sound (parent_exec l) (here l _ _ (by cases l <;> decide)) s hp ok
    refine ⟨_,_,_,run,by cases l <;> decide,by cases l <;> decide,by cases l <;> rfl,?_,
      SymState.regsPreserved (st := (parentNode l).st) (by cases l <;> rfl) s _,?_⟩
    · rw [header,if_pos inner,← ix,← head,← lev]
      cases l <;> rfl
    · intro off
      have same : ((parentNode l).toState s).mem = (LowerFrames.inner0.res.toState s).mem := by cases l <;> rfl
      rw [MachineState.getMem,same]
      change (LowerFrames.inner0.res.toState s).getMem _ = _
      simp only [Result.toState_getMem,LowerFrames.inner0.res,memEval_cons,memEval_nil,
        Addr.eval,E.eval,BinOp.eval,a,ix,ram,BitVec.add_right_inj,links,if_pos inner]
      split_ifs <;> first | rfl | (subst off; rfl)
  · rw [if_neg inner] at hp
    obtain ⟨u,k,start,bound,up,pos,regs,mem⟩ := tip_position hp hj a ix head
    have ub := (regs .x4 (by decide)).trans a
    have ok : (triples l).obligs u := by
      cases l <;> exact ⟨aligned hj ub,valid hj ub 40 4 (by decide) (by decide) (by decide)⟩
    have run := symRun_sound (triples_exec l) (here l _ _ (by cases l <;> decide)) u up ok
    have kc : (triples l).steps ≤ (triples l).cycles := by cases l <;> decide
    have cc : (triples l).cycles ≤ 12 := by cases l <;> decide
    refine ⟨_,_,_,start.trans run,by omega,by omega,by cases l <;> rfl,?_,?_,?_⟩
    · rw [header,if_neg inner,← pos]
      cases l <;> rfl
    · intro r hr
      exact (SymState.regsPreserved (st := (triples l).st) (clob := [.x19,.x20,.x21])
        (by cases l <;> rfl) u _ r hr).trans (regs r (by simp at hr ⊢; tauto))
    · intro off
      have same : ((triples l).toState u).mem = (LowerFrames.triples0.res.toState u).mem := by cases l <;> rfl
      rw [MachineState.getMem,same]
      change (LowerFrames.triples0.res.toState u).getMem _ = _
      simp only [Result.toState_getMem,LowerFrames.triples0.res,memEval_cons,memEval_nil,
        Addr.eval,E.eval,BinOp.eval,ub,pos,BitVec.add_right_inj,links,if_neg inner]
      simp only [mem]
      by_cases fresh : off = 40#64
      · subst off; rfl
      · simp only [if_neg fresh]

private theorem close_exec (l : Layer) :
    symRun {} (part l (atSave l) 5) (pc l (atSave l)) 5 = some (closeRow l) := by
  cases l
  · exact LowerFrames.close2
  · exact LowerFrames.close1
  · exact LowerFrames.close0


def word (l : Layer) (j : Nat) (p first level off old : Word) : Word :=
  if off = 32#64 then header l j first level else links l j first off (common l j p off old)

theorem installRow (hp : s.pc = pc l (atRow l)) (hj : j < count l)
    (a : s.getReg .x4 = addr j) (ix : s.getReg .x8 = w j) (ptr : s.getReg .x9 = p)
    (head : s.getReg .x13 = first) (lev : s.getReg .x14 = level)
    (m : s.getReg .x17 = w (modulus l j)) (cap : s.getReg .x18 = w (capacity l j)) :
    ∃ t k c, Steps (block l) s k c t ∧ k ≤ c ∧ c ≤ 42 ∧ t.pc = nextPC l (j+1) ∧
      t.getReg .x4 = addr (j+1) ∧ t.getReg .x8 = w (j+1) ∧ t.getReg .x9 = advance l j p ∧
      RegsPreserved [.x4,.x8,.x9,.x19,.x20,.x21] s t ∧
      ∀ off : Word, t.getMem (addr j + off) =
        word l j p first level off (s.getMem (addr j + off)) := by
  obtain ⟨start,up⟩ := put_steps hp hj a m
  have bound := count_le l
  let u := (put l).toState s
  have more : u.getReg .x9 = advance l j p := by
    simp only [u,Result.toState_getReg,put,LowerFrames.install.res,RegFile.get,E.eval,BinOp.eval,ptr,cap]
    rfl
  obtain ⟨v,k,c,run,kn,cn,vp,hdr,regs,mem⟩ := link_steps up (by omega) a ix head lev rfl
  have vb := (regs .x4 (by decide)).trans a
  have vi := (regs .x8 (by decide)).trans ix
  have plus : v.getReg .x8 + 1 = w (j+1) := by rw [vi]; exact bv_ofNat_add _ 1
  have ok : (closeRow l).obligs v := by
    cases l <;> exact valid (by omega) vb 32 8 (by decide) (by decide) (by decide)
  have last : Steps (block l) v 5 5 ((closeRow l).toState v) := by
    have h := symRun_sound (close_exec l) (here l _ _ (by cases l <;> decide)) v vp ok
    cases l <;> exact h
  refine ⟨_,_,_,start.trans (run.trans last),by omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · have eq : ((closeRow l).toState v).pc =
        if ((if (v.getReg .x8 + 1).ult (w (count l)) then 1#64 else 0#64) != 0)
          then pc l 7 else pc l (atSave l+5) := by cases l <;> rfl
    rw [eq,plus,BitVec.ult,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    by_cases small : j+1 < count l <;> simp [nextPC,small]
  · have eq : ((closeRow l).toState v).getReg .x4 = v.getReg .x4 + 64 := by cases l <;> rfl
    rw [eq,vb,addr,addr,base,base,Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
    exact bv_ofNat_add _ _
  · cases l <;> exact plus
  · have eq : ((closeRow l).toState v).getReg .x9 = v.getReg .x9 := by cases l <;> rfl
    exact eq.trans ((regs .x9 (by decide)).trans more)
  · intro r hr
    refine (SymState.regsPreserved (st := (closeRow l).st)
      (clob := [.x4,.x8,.x9,.x19,.x20,.x21]) (by cases l <;> rfl) v _ r hr).trans ?_
    rw [regs _ (by simp at hr ⊢; tauto)]
    exact SymState.regsPreserved (st := LowerFrames.install.res.st)
      (clob := [.x4,.x8,.x9,.x19,.x20,.x21]) rfl s _ r hr
  · intro off
    have same : ((closeRow l).toState v).mem = (LowerFrames.close0.res.toState v).mem := by cases l <;> rfl
    rw [MachineState.getMem,same]
    change (LowerFrames.close0.res.toState v).getMem _ = _
    simp only [Result.toState_getMem,LowerFrames.close0.res,memEval_cons,memEval_nil,
      Addr.eval,E.eval,vb,hdr,BitVec.add_right_inj,word]
    rw [mem,put_mem a ix ptr m cap]
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w pc start atRow atTip atSave count count_le addr base addr_nat cut bias leaf header links nextPC
position origin level checkDepth newDepth scratch clobber seekPC length length_eq init seek low high)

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
      simp only [origin,LowerFrames.position,if_pos cross]
    · change s.getReg .x14 + (-1#64) = _
      rw [lev]
      simp only [level,LowerFrames.position,if_pos cross]
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
  · rw [if_neg cross] at vp
    unfold origin at cross
    refine ⟨_,_,start,by decide,vp,?_,?_,
      SymState.regsPreserved (st := (checkDepth l).st) rfl s _,rfl⟩
    · simp only [origin,LowerFrames.position,if_neg cross]
      exact head
    · simp only [level,LowerFrames.position,if_neg cross]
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

private theorem init_exec (l : Layer) :
    symRun {} (part l 0 7) (pc l 0) 7 = some (init l) := by
  cases l
  · exact LowerFrames.begin2
  · exact LowerFrames.begin1
  · exact LowerFrames.begin0

structure Primed (l : Layer) (s t : MachineState) : Prop where
  atPC : t.pc = pc l (atSave l+5)
  root : t.getReg .x6 = 0x92040
  keep : RegsPreserved clobber s t
  heap : Heap l (length l) s t

theorem run (hp : s.pc = start l) :
    ∃ t k c, Steps (block l) s k c t ∧ k ≤ c ∧ c ≤ 7 + 74 * length l ∧ Primed l s t := by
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
  have pre : u.mem = s.mem := by cases l <;> rfl
  refine ⟨_,_,_,start.trans steps,by omega,by omega,vp,?_,?_,?_,?_⟩
  · exact (kept .x6 (by decide)).trans (by cases l <;> rfl)
  · intro r hr
    have h : r ∉ scratch := fun m => hr (List.mem_append_left _ m)
    exact (kept r h).trans (SymState.regsPreserved (st := (init l).st)
      (clob := clobber) (by cases l <;> rfl) s _ r hr)
  · intro a ha
    simpa only [MachineState.getMem,pre] using heap.outside a ha
  · intro i lo hi off ho
    simpa only [MachineState.getMem,pre] using heap.fieldAt i lo hi off ho
end

end Alias29.U2752.LogHeap
