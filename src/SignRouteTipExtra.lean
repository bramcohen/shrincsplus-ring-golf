import SymIrAbbrev2752
import SignLowerPacket
import SignRingRun2752

/-! After a lower tree tip's first query, HT1 and HT2 hash the answer
once more. The second query reuses the stored tree index. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open LowerFrames (tipPC choose w seekPC First)
open Issued (QueryAt)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 2100000

variable {l : Layer} {s t u : MachineState} {a : BitVec 256} {h : Hash}

structure Answer (s : MachineState) (a : BitVec 256) : Prop where
  mode : s.getReg .x5 = 0
  src : s.getReg .x10 = 0x2000
  len : s.getReg .x11 = 64
  dst : s.getReg .x12 = 0x2040
  radix : s.getReg .x27 = 131
  words : ∀ j < 4, s.getMem (0x2040 + w (8*j)) = a.extractLsb' (64*j) 64

def Away (x : Word) := x.toNat < 0x2000 ∨ 0x2060 ≤ x.toNat

def clobber : List Reg := [.x8,.x9,.x13,.x14,.x15,.x16,.x18,.x19]

structure Frame (s t : MachineState) : Prop where
  keep : RegsPreserved clobber s t
  mem : ∀ x, Away x → t.getMem x = s.getMem x
  index : t.getMem 0x2008 = s.getMem 0x2008

theorem Frame.trans (f : Frame s t) (g : Frame t u) : Frame s u :=
  ⟨f.keep.trans g.keep (fun _ z => z) (fun _ z => z),
    fun x hx => (g.mem x hx).trans (f.mem x hx),g.index.trans f.index⟩

def secondCode : List (BitVec 32) :=
  [0x01849493,0x0184d493,0x40048493,0x40048493,0x00953023,0x00063403,0x00853823,0x00863403,
   0x00853c23,0x01063403,0x02853023,0x01863403,0x02853423,0x02053823,0x02053c23,0x00000073]

private theorem code_at (more : l ≠ .ht0) : CodeAt image (tipPC l + 124) secondCode := by
  cases l
  · exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  · exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  · exact (more rfl).elim

abbrev extra.res : Result :=
  let e0 := (bA (eR .x12) (eC 24))
  let e1 := (.ld e0)
  let e2 := (bL (eR .x9) (eC 24))
  let e3 := (bR e2 (eC 24))
  let e4 := (bA e3 (eC 0x800))
  ⟨⟨{ RegFile.init with r8 := e1, r9 := e4 }, [((mA .x10 56), (eC 0)), ((mA .x10 48), (eC 0)), ((mA .x10 40), e1), ((mA .x10 32), (.ld (bA (eR .x12) (eC 16)))), ((mA .x10 24), (.ld (bA (eR .x12) (eC 8)))), ((mA .x10 16), (.ld (eR .x12))), ((mA .x10 0), e4)], [.valid (mA .x10 56) 8, .valid (mA .x10 48) 8, .valid (mA .x10 40) 8, .ne (mA .x12 24) (mA .x10 0), .ne (mA .x12 24) (mA .x10 16), .ne (mA .x12 24) (mA .x10 24), .ne (mA .x12 24) (mA .x10 32), .valid (mA .x12 24) 8, .valid (mA .x10 32) 8, .ne (mA .x12 16) (mA .x10 0), .ne (mA .x12 16) (mA .x10 16), .ne (mA .x12 16) (mA .x10 24), .valid (mA .x12 16) 8, .valid (mA .x10 24) 8, .ne (mA .x12 8) (mA .x10 0), .ne (mA .x12 8) (mA .x10 16), .valid (mA .x12 8) 8, .valid (mA .x10 16) 8, .ne (mA .x12 0) (mA .x10 0), .valid (mA .x12 0) 8, .valid (mA .x10 0) 8]⟩, (eC 0x45e4), .ecall, 15, 15⟩
theorem extra : (symRun {noAlias := true} secondCode (tipPC .ht1 + 124) 16) = some extra.res := by rfl

def pack (l : Layer) := { extra.res with pc := .c (tipPC l + 184) }
def packet (l : Layer) (s : MachineState) := (pack l).toState s

private theorem pack_exec (l : Layer) :
    symRun {noAlias := true} secondCode (tipPC l + 124) 16 = some (pack l) := by
  cases l <;> rfl

def tag (x : Word) := ((x <<< (24 : Nat)) >>> (24 : Nat)) + 2048

def words (header index : Word) (a : BitVec 256) : Nat → Word
  | 0 => tag header
  | 1 => index
  | 2 => a.extractLsb' 0 64
  | 3 => a.extractLsb' 64 64
  | 4 => a.extractLsb' 128 64
  | 5 => a.extractLsb' 192 64
  | _ => 0

def query (header index : Word) (a : BitVec 256) := mkQuery 1 le_rfl (words header index a)

private theorem stores (l : Layer) (ans : Answer s a) (x : Word) :
    (packet l s).getMem x =
      if x = 0x2038 then 0 else if x = 0x2030 then 0
      else if x = 0x2028 then a.extractLsb' 192 64 else if x = 0x2020 then a.extractLsb' 128 64
      else if x = 0x2018 then a.extractLsb' 64 64 else if x = 0x2010 then a.extractLsb' 0 64
      else if x = 0x2000 then tag (s.getReg .x9) else s.getMem x := by
  have w0 : s.getMem 0x2040 = a.extractLsb' 0 64 := ans.words 0 (by decide)
  have w1 : s.getMem 0x2048 = a.extractLsb' 64 64 := ans.words 1 (by decide)
  have w2 : s.getMem 0x2050 = a.extractLsb' 128 64 := ans.words 2 (by decide)
  have w3 : s.getMem 0x2058 = a.extractLsb' 192 64 := ans.words 3 (by decide)
  simp only [packet,Result.toState_getMem,pack,extra.res,memEval_cons,memEval_nil,Addr.eval,
    E.eval,BinOp.eval,ans.src,ans.dst,BitVec.add_zero]
  change (if x = (0x2038:Word) then 0 else if x = 0x2030 then 0
    else if x = 0x2028 then s.getMem 0x2058 else if x = 0x2020 then s.getMem 0x2050
    else if x = 0x2018 then s.getMem 0x2048 else if x = 0x2010 then s.getMem 0x2040
    else if x = 0x2000 then tag (s.getReg .x9) else s.getMem x) = _
  rw [w0,w1,w2,w3]

theorem second (more : l ≠ .ht0) (pc : s.pc = tipPC l + 124) (ans : Answer s a) :
    Steps image s 15 15 (packet l s) ∧
    QueryAt image (query (s.getReg .x9) (s.getMem 0x2008) a) (packet l s) := by
  have ok : (pack l).obligs s := by
    simp only [Result.obligs,pack,extra.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ans.src,ans.dst]
    decide
  refine ⟨symRun_sound (pack_exec l) (code_at more) s pc ok,
    symRun_ecall (pack_exec l) (code_at more) s ok rfl,ans.mode,?_,?_⟩
  · exact hashArgumentsValid_of (packet l s) 0x2000 0x2040 1 ans.src ans.len ans.dst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine hashInput_eq_mkQuery (packet l s) 0x2000 1 le_rfl _ ans.src ans.len
      (by decide) (by decide) ?_
    intro j hj
    rw [stores l ans]
    interval_cases j <;> rfl

theorem second_reply (l : Layer) (ans : Answer s a) (b : BitVec 256) :
    Answer (writeHash (packet l s) b) b ∧ Frame s (writeHash (packet l s) b) := by
  have dst : (packet l s).getReg .x12 = 0x2040 := ans.dst
  refine ⟨⟨ans.mode,ans.src,ans.len,ans.dst,ans.radix,?_⟩,
    SymState.regsPreserved (st := (pack l).st) rfl s ((pack l).pc.eval s),?_,?_⟩
  · intro j hj
    rw [writeHash,dst]
    interval_cases j <;> rfl
  · intro x hx
    rw [writeHash,dst]
    simp only [MachineState.getMem_setPC,MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hx (by unfold Away; decide))]
    rw [stores l ans]
    split_ifs <;> first | rfl | (subst x; exact absurd hx (by unfold Away; decide))
  · rw [writeHash,dst]
    change (packet l s).getMem 0x2008 = _
    rw [stores l ans]
    rfl

#print axioms second
#print axioms second_reply
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
