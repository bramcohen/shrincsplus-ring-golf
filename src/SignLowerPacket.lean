import SignLowerTip
import IssuedPaths

/-! The packet for the first lower tip. The three limbs at offsets
16, 40 and 64 contribute to the header. Each pair of low limbs goes
into the HASH input at its original width. -/
namespace Alias29.U2752.LowerFrames.Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

open Issued (QueryAt)
open PaidSign (Piece)
open Signer.Scan.Attached (callPC resultPC)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)

variable {s t : MachineState} {l : Layer}

def code : List (BitVec 32) :=
  [0x02826403,0x02023483,0x00426883,0x00026903,0x412888b3,0x0058d893,0x02189913,0x0124e4b3,
   0x00043683,0x00d53823,0x00843683,0x00d53c23,0x01043683,0x02869693,0x00d4e4b3,
   0x01843683,0x02d53023,0x02043683,0x02d53423,0x02843683,0x02969693,0x00d4e4b3,
   0x03043683,0x02d53823,0x03843683,0x02d53c23,0x04043683,0x02a69693,0x00d4e4b3,
   0x00953023,0x00000073]

private theorem code_at (l : Layer) : CodeAt image (tipPC l) code := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev block.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 40#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.un (.ld .wu 0) e1)
  let e3 : E := (.bin .add (.reg .x4) (.c 32#64))
  let e4 : E := (.ld e3)
  let e5 : E := (.ld (.reg .x4))
  let e6 : E := (.un (.ld .wu 4) e5)
  let e7 : E := (.un (.ld .wu 0) e5)
  let e8 : E := (.bin .sub e6 e7)
  let e9 : E := (.bin .srl e8 (.c 5#64))
  let e10 : E := (.bin .sll e9 (.c 33#64))
  let e11 : E := (.bin .or e4 e10)
  let e12 : E := (.bin .add e2 (.c 16#64))
  let e13 : E := (.ld e12)
  let e14 : E := (.bin .sll e13 (.c 40#64))
  let e15 : E := (.bin .or e11 e14)
  let e16 : E := (.bin .add e2 (.c 40#64))
  let e17 : E := (.ld e16)
  let e18 : E := (.bin .sll e17 (.c 41#64))
  let e19 : E := (.bin .or e15 e18)
  let e20 : E := (.bin .add e2 (.c 64#64))
  let e21 : E := (.ld e20)
  let e22 : E := (.bin .sll e21 (.c 42#64))
  let e23 : E := (.bin .or e19 e22)
  ⟨⟨{ RegFile.init with r8 := e2, r9 := e23, r13 := e22, r17 := e9, r18 := e10 }, [(⟨(some (.reg .x10)), 0#64⟩, e23), (⟨(some (.reg .x10)), 56#64⟩, (.ld (.bin .add e2 (.c 56#64)))), (⟨(some (.reg .x10)), 48#64⟩, (.ld (.bin .add e2 (.c 48#64)))), (⟨(some (.reg .x10)), 40#64⟩, (.ld (.bin .add e2 (.c 32#64)))), (⟨(some (.reg .x10)), 32#64⟩, (.ld (.bin .add e2 (.c 24#64)))), (⟨(some (.reg .x10)), 24#64⟩, (.ld (.bin .add e2 (.c 8#64)))), (⟨(some (.reg .x10)), 16#64⟩, (.ld e2))], [.valid ⟨(some (.reg .x10)), 0#64⟩ 8, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 40#64⟩, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 48#64⟩, .ne ⟨(some e2), 64#64⟩ ⟨(some (.reg .x10)), 56#64⟩, .valid ⟨(some e2), 64#64⟩ 8, .valid ⟨(some (.reg .x10)), 56#64⟩ 8, .ne ⟨(some e2), 56#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 56#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some e2), 56#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .ne ⟨(some e2), 56#64⟩ ⟨(some (.reg .x10)), 40#64⟩, .ne ⟨(some e2), 56#64⟩ ⟨(some (.reg .x10)), 48#64⟩, .valid ⟨(some e2), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .ne ⟨(some e2), 48#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 48#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some e2), 48#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .ne ⟨(some e2), 48#64⟩ ⟨(some (.reg .x10)), 40#64⟩, .valid ⟨(some e2), 48#64⟩ 8, .ne ⟨(some e2), 40#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 40#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some e2), 40#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .ne ⟨(some e2), 40#64⟩ ⟨(some (.reg .x10)), 40#64⟩, .valid ⟨(some e2), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .ne ⟨(some e2), 32#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 32#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .ne ⟨(some e2), 32#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .valid ⟨(some e2), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .ne ⟨(some e2), 24#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 24#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .valid ⟨(some e2), 24#64⟩ 8, .ne ⟨(some e2), 16#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .ne ⟨(some e2), 16#64⟩ ⟨(some (.reg .x10)), 24#64⟩, .valid ⟨(some e2), 16#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .ne ⟨(some e2), 8#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .valid ⟨(some e2), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 16#64⟩ 8, .valid ⟨(some e2), 0#64⟩ 8, .valid ⟨(some (.reg .x4)), 0#64⟩ 4, .valid ⟨(some (.reg .x4)), 4#64⟩ 4, .valid ⟨(some (.reg .x4)), 32#64⟩ 8, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 40#64⟩ 4]⟩, (.c 0x3ad0#64), .ecall, 30, 30⟩
theorem block : (symRun { noAlias := true } code (tipPC .ht0) 31) = some block.res := by rfl

def prepare (l : Layer) := { block.res with pc := .c (tipPC l + 120) }
def request (l : Layer) (t : MachineState) := (prepare l).toState t

private theorem prepare_exec (l : Layer) :
    symRun { noAlias := true } code (tipPC l) 31 = some (prepare l) := by cases l <;> rfl

def limb (s : MachineState) (i : Nat) := s.getMem (0x80000 + w (8*i))

def tag (l : Layer) (s : MachineState) : Word :=
  choose l 0x100 0x1100 0x2100 ||| (limb s 2 <<< (40 : Nat)) |||
    (limb s 5 <<< (41 : Nat)) ||| (limb s 8 <<< (42 : Nat))

def words (l : Layer) (s : MachineState) : Nat → Word
  | 0 => tag l s
  | 1 => s.getMem 0xb2008
  | 2 => limb s 0
  | 3 => limb s 1
  | 4 => limb s 3
  | 5 => limb s 4
  | 6 => limb s 6
  | _ => limb s 7

def query (l : Layer) (s : MachineState) := mkQuery 1 le_rfl (words l s)

private theorem triple (f : First l s t) :
    (extractWord32 (t.getMem (t.getReg .x4 + 40#64)) 0).zeroExtend 64 = 0x80000#64 := by
  change TopSeek.word t (t.getReg .x4) 40 = _
  rw [TopSeek.word_eq_getWord32 (by rw [f.frame]; cases l <;> decide)]
  exact congrArg (BitVec.zeroExtend 64) f.triple

private theorem empty (f : First l s t) :
    (extractWord32 (t.getMem (t.getReg .x4)) 1).zeroExtend 64 =
    (extractWord32 (t.getMem (t.getReg .x4)) 0).zeroExtend 64 := by
  have al : (t.getReg .x4).toNat % 8 = 0 := by rw [f.frame]; cases l <;> decide
  have h : TopSeek.word t (t.getReg .x4) 4 = TopSeek.word t (t.getReg .x4) 0 := by
    rw [TopSeek.word_eq_getWord32 al,TopSeek.word_eq_getWord32 al]
    exact congrArg (BitVec.zeroExtend 64) f.empty
  simp only [TopSeek.word,show alignToDword (w 4) = 0#64 from rfl,
    show alignToDword (w 0) = 0#64 from rfl,BitVec.add_zero] at h
  exact h

private theorem valid (f : First l s t) : (prepare l).obligs t := by
  simp only [Result.obligs,prepare,block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
    BinOp.eval,UnOp.eval,LoadKind.fromWord,f.packet]
  simp only [triple f]
  rw [f.frame]
  cases l <;> decide

theorem run (f : First l s t) : Steps image t 30 30 (request l t) :=
  symRun_sound (prepare_exec l) (code_at l) t f.pc (valid f)

private theorem stores (f : First l s t) (a : Word) :
    (request l t).getMem a =
      if a = 0x2000 then tag l t else if a = 0x2038 then limb t 7
      else if a = 0x2030 then limb t 6 else if a = 0x2028 then limb t 4
      else if a = 0x2020 then limb t 3 else if a = 0x2018 then limb t 1
      else if a = 0x2010 then limb t 0 else t.getMem a := by
  have head : t.getMem (t.getReg .x4 + 32#64) = choose l 0x100 0x1100 0x2100 := f.header
  simp only [request,Result.toState_getMem,prepare,block.res,memEval_cons,memEval_nil,Addr.eval,
    E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord,f.packet,head]
  simp only [triple f,empty f,BitVec.sub_self,BitVec.add_zero]
  rw [show (0#64 >>> ((5#64).toNat % 64)) <<< ((33#64).toNat % 64) = 0#64 by rfl,BitVec.or_zero]
  rfl

theorem outside (f : First l s t) (a : Word) (ha : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) :
    (request l t).getMem a = t.getMem a := by
  rw [stores f]
  split_ifs <;> first | rfl | (subst a; exact absurd ha (by decide))

def scratch : List Reg := [.x8,.x9,.x13,.x17,.x18]

theorem kept (l : Layer) (t : MachineState) : RegsPreserved scratch t (request l t) :=
  SymState.regsPreserved (st := (prepare l).st) rfl t _

theorem input (f : First l s t) (j : Nat) (hj : j < 8) :
    (request l t).getMem (0x2000 + w (8*j)) = words l s j := by
  have eq (i : Nat) (hi : i < 9) : limb t i = limb s i := f.contents i hi
  have tag_eq : tag l t = tag l s := by
    rw [tag,tag,eq 2 (by decide),eq 5 (by decide),eq 8 (by decide)]
  rw [stores f,tag_eq,eq 7 (by decide),eq 6 (by decide),eq 4 (by decide),eq 3 (by decide),
    eq 1 (by decide),eq 0 (by decide)]
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals first | rfl | exact f.index

theorem at_hash (f : First l s t) : QueryAt image (query l s) (request l t) := by
  have op := symRun_ecall (prepare_exec l) (code_at l) t (valid f) rfl
  have valid := hashArgumentsValid_of (request l t) 0x2000 0x2040 1 f.packet f.size f.output
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨op,f.mode,valid,hashInput_eq_mkQuery _ 0x2000 1 le_rfl _ f.packet f.size
    (by decide) (by decide) (input f)⟩

theorem first_hash (hp : s.pc = resumePC l) :
    ∃ t k c, Steps image s k c (request l t) ∧ k ≤ c ∧
      c ≤ 72 + 74 * length l + 18 * joins l ∧ First l s t ∧
      QueryAt image (query l s) (request l t) := by
  obtain ⟨t,k,c,build,kc,cc,f⟩ := first_tip hp
  exact ⟨t,_,_,build.trans (run f),by omega,by omega,f,at_hash f⟩

theorem reply_frame (f : First l s t) (a : BitVec 256) (p : Word)
    (hp : p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat) :
    (writeHash (request l t) a).getMem p = t.getMem p := by
  have dst : (request l t).getReg .x12 = 0x2040 := f.output
  rw [writeHash,dst]
  simp only [MachineState.getMem_setPC,MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hp (by decide))]
  exact outside f p (by omega)

/-- The leaf routine must return with the saved link and index. An
extra predicate can carry the caller's invariant and leaf values. -/
structure Returned (l : Layer) (s u : MachineState) : Prop where
  pc : u.pc = resumePC l
  state : u.getReg .x2 = s.getReg .x2
  link : u.getMem 0xb2000 = resultPC l
  index : u.getMem 0xb2008 = s.getReg .x11

def Answered (l : Layer) (s : MachineState) (h : Hash) (extra : MachineState → Prop)
    (v : MachineState) : Prop :=
  ∃ u t, Returned l s u ∧ extra u ∧ First l u t ∧
    v = writeHash (request l t) (h (query l u))

theorem Answered.control {v : MachineState} {h : Hash} {extra : MachineState → Prop}
    (post : Answered l s h extra v) :
    v.pc = tipPC l + 124 ∧ v.getReg .x2 = s.getReg .x2 ∧ v.getReg .x4 = addr (cut l) ∧
    v.getMem 0xb2000 = resultPC l ∧ v.getMem 0xb2008 = s.getReg .x11 := by
  obtain ⟨u,t,ret,_,f,rfl⟩ := post
  refine ⟨?_,?_,?_,?_,?_⟩
  · change tipPC l + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  · exact (kept l t .x2 (by decide)).trans (f.state.trans ret.state)
  · exact (kept l t .x4 (by decide)).trans f.frame
  · rw [reply_frame f _ _ (by decide),
      f.mem _ (by decide) (by decide) (.inr (by cases l <;> decide)),ret.link]
  · rw [reply_frame f _ _ (by decide),
      f.mem _ (by decide) (by decide) (.inr (by cases l <;> decide)),ret.index]

/-- Conditional composition from the caller, charging one more block
than the leaf routine. No other execution segment is assumed. -/
theorem piece (hp : s.pc = callPC l) {h : Hash} {b : Nat} {extra : MachineState → Prop}
    (leaves : ∀ v, Leaf l (resultPC l) s v →
      Piece image h (fun u => Returned l s u ∧ extra u) v b) :
    Piece image h (Answered l s h extra) s (b+1) := by
  obtain ⟨v,start,entry⟩ := to_leaves hp
  have before : Piece image h (fun u => Returned l s u ∧ extra u) s b := by
    obtain ⟨_,body⟩ := leaves v entry
    exact ⟨_,.steps start body⟩
  refine before.bind ?_
  rintro u ⟨ret,keep⟩
  obtain ⟨t,k,c,steps,_,_,f,q⟩ := first_hash ret.pc
  have charge : (hashInput (request l t)).blocks + 0 = 1 := by rw [q.input]; rfl
  rw [← charge]
  refine ⟨_,.steps steps (.hash q.op q.mode q.valid (.next ?_))⟩
  exact ⟨u,t,ret,keep,f,by rw [q.input]⟩

#print axioms Answered.control
#print axioms piece
#print axioms at_hash
#print axioms first_hash
end Alias29.U2752.LowerFrames.Packet
