import SymIrAbbrev2752
import SignLowerInstall

/-! Install a frame's child or triple pointer, pack its header and
advance to the next record on each of the three lower trees. -/
namespace Alias29.U2752.LowerFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000


variable {s : MachineState} {l : Layer} {j : Nat} {p first level : Word}

abbrev inner0.res : Result :=
  ⟨⟨{ RegFile.init with r19 := (bO (bO (bL (bS (eR .x8) (eR .x13)) (eC 16)) (bL (eR .x14) (eC 28))) (eC 0x200)), r20 := (eC 0x200) }, [((mA .x4 16), (.bin (.st .w 0) (.ld (bA (eR .x4) (eC 16))) (bA (bL (eR .x8) (eC 7)) (eR .x20))))], [.align8 (eR .x4), .valid (mA .x4 16) 4]⟩, (eC 0x3928), .jump, 10, 10⟩
theorem inner0 : (symRun {} (part .ht0 83 10) (pc .ht0 83) 10) = some inner0.res := by rfl
abbrev inner1.res : Result :=
  ⟨⟨{ RegFile.init with r19 := (bO (bO (bL (bS (eR .x8) (eR .x13)) (eC 16)) (bL (eR .x14) (eC 28))) (eC 0x1200)), r20 := (eC 0x1200) }, [((mA .x4 16), (.bin (.st .w 0) (.ld (bA (eR .x4) (eC 16))) (bA (bL (eR .x8) (eC 7)) (eR .x20))))], [.align8 (eR .x4), .valid (mA .x4 16) 4]⟩, (eC 0x43fc), .jump, 11, 11⟩
theorem inner1 : (symRun {} (part .ht1 93 11) (pc .ht1 93) 11) = some inner1.res := by rfl
abbrev inner2.res : Result :=
  ⟨⟨{ RegFile.init with r19 := (bO (bO (bL (bS (eR .x8) (eR .x13)) (eC 16)) (bL (eR .x14) (eC 28))) (eC 0x2200)), r20 := (eC 0x2200) }, [((mA .x4 16), (.bin (.st .w 0) (.ld (bA (eR .x4) (eC 16))) (bA (bL (eR .x8) (eC 7)) (eR .x20))))], [.align8 (eR .x4), .valid (mA .x4 16) 4]⟩, (eC 0x4f00), .jump, 11, 11⟩
theorem inner2 : (symRun {} (part .ht2 83 11) (pc .ht2 83) 11) = some inner2.res := by rfl
abbrev triples0.res : Result :=
  ⟨⟨{ RegFile.init with r19 := (bO (bL (eR .x19) (eC 16)) (eC 0x100)), r20 := (eC 0x100), r21 := (eC 0x80000) }, [((mA .x4 40), (.bin (.st .w 0) (.ld (bA (eR .x4) (eC 40))) (bA (bM (eC 72) (eR .x19)) (eC 0x80000))))], [.align8 (eR .x4), .valid (mA .x4 40) 4]⟩, (eC 0x3928), .fuel, 8, 11⟩
theorem triples0 : (symRun {} (part .ht0 98 8) (pc .ht0 98) 8) = some triples0.res := by rfl
abbrev triples1.res : Result :=
  ⟨⟨{ RegFile.init with r19 := (bO (bL (eR .x19) (eC 16)) (eC 0x1100)), r20 := (eC 0x1100), r21 := (eC 0x80000) }, [((mA .x4 40), (.bin (.st .w 0) (.ld (bA (eR .x4) (eC 40))) (bA (bM (eC 72) (eR .x19)) (eC 0x80000))))], [.align8 (eR .x4), .valid (mA .x4 40) 4]⟩, (eC 0x43fc), .fuel, 9, 12⟩
theorem triples1 : (symRun {} (part .ht1 109 9) (pc .ht1 109) 9) = some triples1.res := by rfl
abbrev triples2.res : Result :=
  ⟨⟨{ RegFile.init with r19 := (bO (bL (eR .x19) (eC 16)) (eC 0x2100)), r20 := (eC 0x2100), r21 := (eC 0x80000) }, [((mA .x4 40), (.bin (.st .w 0) (.ld (bA (eR .x4) (eC 40))) (bA (bM (eC 72) (eR .x19)) (eC 0x80000))))], [.align8 (eR .x4), .valid (mA .x4 40) 4]⟩, (eC 0x4f00), .fuel, 9, 12⟩
theorem triples2 : (symRun {} (part .ht2 99 9) (pc .ht2 99) 9) = some triples2.res := by rfl

def parentNode (l : Layer) := choose l inner0.res inner1.res inner2.res
def triples (l : Layer) := choose l triples0.res triples1.res triples2.res

private theorem parent_exec (l : Layer) :
    symRun {} (part l (atRow l+20) (choose l 10 11 11)) (pc l (atRow l+20))
      (choose l 10 11 11) = some (parentNode l) := by
  cases l
  · exact inner2
  · exact inner1
  · exact inner0

private theorem triples_exec (l : Layer) :
    symRun {} (part l (atTip l+5) (choose l 8 9 9)) (pc l (atTip l+5))
      (choose l 8 9 9) = some (triples l) := by
  cases l
  · exact triples2
  · exact triples1
  · exact triples0

private theorem link_steps
    (hp : s.pc = if j < count l / 2 then pc l (atRow l+20) else pc l (atTip l)) (hj : j < 1984)
    (a : s.getReg .x4 = addr j) (ix : s.getReg .x8 = w j) (head : s.getReg .x13 = first)
    (lev : s.getReg .x14 = level) (ram : s.getReg .x20 = 0x92000) :
    ∃ t k c, Steps image s k c t ∧ k ≤ c ∧ c ≤ 17 ∧ t.pc = pc l (atSave l) ∧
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
      have same : ((parentNode l).toState s).mem = (inner0.res.toState s).mem := by cases l <;> rfl
      rw [MachineState.getMem,same]
      change (inner0.res.toState s).getMem _ = _
      simp only [Result.toState_getMem,inner0.res,memEval_cons,memEval_nil,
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
      have same : ((triples l).toState u).mem = (triples0.res.toState u).mem := by cases l <;> rfl
      rw [MachineState.getMem,same]
      change (triples0.res.toState u).getMem _ = _
      simp only [Result.toState_getMem,triples0.res,memEval_cons,memEval_nil,
        Addr.eval,E.eval,BinOp.eval,ub,pos,BitVec.add_right_inj,links,if_neg inner]
      simp only [mem]
      by_cases fresh : off = 40#64
      · subst off; rfl
      · simp only [if_neg fresh]

abbrev close0.res : Result :=
  let e0 := (bA (eR .x8) (eC 1))
  let e1 := (.bin .sltu e0 (eC 0x400))
  ⟨⟨{ RegFile.init with r4 := (bA (eR .x4) (eC 64)), r8 := e0, r19 := e1 }, [((mA .x4 32), (eR .x19))], [.valid (mA .x4 32) 8]⟩, (.ite .ne e1 (eC 0) (eC 0x379c) (eC 0x393c)), .branch, 5, 5⟩
theorem close0 : (symRun {} (part .ht0 106 5) (pc .ht0 106) 5) = some close0.res := by rfl
abbrev close1.res : Result :=
  let e0 := (bA (eR .x8) (eC 1))
  let e1 := (.bin .sltu e0 (eC 0x7c0))
  ⟨⟨{ RegFile.init with r4 := (bA (eR .x4) (eC 64)), r8 := e0, r19 := e1 }, [((mA .x4 32), (eR .x19))], [.valid (mA .x4 32) 8]⟩, (.ite .ne e1 (eC 0) (eC 0x4240) (eC 0x4410)), .branch, 5, 5⟩
theorem close1 : (symRun {} (part .ht1 118 5) (pc .ht1 118) 5) = some close1.res := by rfl
abbrev close2.res : Result :=
  let e0 := (bA (eR .x8) (eC 1))
  let e1 := (.bin .sltu e0 (eC 0x400))
  ⟨⟨{ RegFile.init with r4 := (bA (eR .x4) (eC 64)), r8 := e0, r19 := e1 }, [((mA .x4 32), (eR .x19))], [.valid (mA .x4 32) 8]⟩, (.ite .ne e1 (eC 0) (eC 0x4d6c) (eC 0x4f14)), .branch, 5, 5⟩
theorem close2 : (symRun {} (part .ht2 108 5) (pc .ht2 108) 5) = some close2.res := by rfl

def closeRow (l : Layer) := choose l close0.res close1.res close2.res

private theorem close_exec (l : Layer) :
    symRun {} (part l (atSave l) 5) (pc l (atSave l)) 5 = some (closeRow l) := by
  cases l
  · exact close2
  · exact close1
  · exact close0

/-- The exact replacement for a doubleword at an arbitrary offset. -/
def word (l : Layer) (j : Nat) (p first level off old : Word) : Word :=
  if off = 32#64 then header l j first level else links l j first off (common l j p off old)

def nextPC (l : Layer) (j : Nat) := if j < count l then pc l 7 else pc l (atSave l+5)

theorem installRow (hp : s.pc = pc l (atRow l)) (hj : j < count l)
    (a : s.getReg .x4 = addr j) (ix : s.getReg .x8 = w j) (ptr : s.getReg .x9 = p)
    (head : s.getReg .x13 = first) (lev : s.getReg .x14 = level)
    (m : s.getReg .x17 = w (modulus l j)) (cap : s.getReg .x18 = w (capacity l j)) :
    ∃ t k c, Steps image s k c t ∧ k ≤ c ∧ c ≤ 42 ∧ t.pc = nextPC l (j+1) ∧
      t.getReg .x4 = addr (j+1) ∧ t.getReg .x8 = w (j+1) ∧ t.getReg .x9 = advance l j p ∧
      RegsPreserved [.x4,.x8,.x9,.x19,.x20,.x21] s t ∧
      ∀ off : Word, t.getMem (addr j + off) =
        word l j p first level off (s.getMem (addr j + off)) := by
  obtain ⟨start,up⟩ := put_steps hp hj a m
  have bound := count_le l
  let u := (put l).toState s
  have more : u.getReg .x9 = advance l j p := by
    simp only [u,Result.toState_getReg,put,install.res,RegFile.get,E.eval,BinOp.eval,ptr,cap]
    rfl
  obtain ⟨v,k,c,run,kn,cn,vp,hdr,regs,mem⟩ := link_steps up (by omega) a ix head lev rfl
  have vb := (regs .x4 (by decide)).trans a
  have vi := (regs .x8 (by decide)).trans ix
  have plus : v.getReg .x8 + 1 = w (j+1) := by rw [vi]; exact bv_ofNat_add _ 1
  have ok : (closeRow l).obligs v := by
    cases l <;> exact valid (by omega) vb 32 8 (by decide) (by decide) (by decide)
  have last : Steps image v 5 5 ((closeRow l).toState v) := by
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
    exact SymState.regsPreserved (st := install.res.st)
      (clob := [.x4,.x8,.x9,.x19,.x20,.x21]) rfl s _ r hr
  · intro off
    have same : ((closeRow l).toState v).mem = (close0.res.toState v).mem := by cases l <;> rfl
    rw [MachineState.getMem,same]
    change (close0.res.toState v).getMem _ = _
    simp only [Result.toState_getMem,close0.res,memEval_cons,memEval_nil,
      Addr.eval,E.eval,vb,hdr,BitVec.add_right_inj,word]
    rw [mem,put_mem a ix ptr m cap]

#print axioms installRow
end Alias29.U2752.LowerFrames
