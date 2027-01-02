import Alias29DpMath
import Alias29TreePackets
import KeygenImage2752
import SignImage2752

/-! Common HT3 leaf setup in key generation and signing. The 412 leaves
fall into 34 groups of twelve and a final group of four. -/

namespace Alias29.U2752.TreeLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme
open Alias29.Images.FieldTree Alias29.Images.Dp
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 650000

/-- From leaf entry to the first instruction of the coefficient loop. -/
def code : List (BitVec 32) :=
  [0x00000213, 0x00000293, 0x08300d13, 0x00002537, 0x00b53423, 0x04000593, 0x000801b7,
   0x00c00313, 0x02625333, 0x00c00393, 0x02727db3, 0x19c00393, 0x404383b3, 0x01b383b3,
   0x00c3b413, 0x00041463, 0x00c00393,
   0x01003a03, 0x01453823, 0x01803a03, 0x01453c23, 0x02053023, 0x02053423, 0x02053823,
   0x02053c23, 0x00004637, 0x01031a13, 0x00003ab7, 0x001a8a93, 0x015a6a33, 0x10000ab7,
   0x00138b13, 0x01453023, 0x00000073, 0x015a0a33, 0x02060613, 0xfffb0b13, 0xfe0b16e3,
   0x00005437, 0x00139f13, 0x001f0f13, 0x00004eb7, 0x001009b7, 0x00c99993, 0x00000893,
   0x00000913]

theorem keygen_at : CodeAt Keygen.Image2752.image 5956 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 18500 in
set_option maxHeartbeats 1800000 in
theorem signer_at : CodeAt Signer.image 24068 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private def enterCode := code.take 7
private def groupCode := (code.drop 7).take 9
private def fullCode := (code.drop 16).take 1
private def prepareCode := (code.drop 17).take 15

abbrev enter.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 0x80000#64), r4 := (.c 0#64), r5 := (.c 0#64), r10 := (.c 0x2000#64), r11 := (.c 64#64), r26 := (.c 131#64) }, [(⟨none, 0x2008#64⟩, (.reg .x11))], []⟩, (.c 0x101c#64), .fuel, 7, 7⟩
theorem enter : (symRun {} enterCode 4096#64 7) = some enter.res := by rfl
abbrev group.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sub (.c 0x19c#64) (.reg .x4))
  let e1 : E := (.bin .remu (.reg .x4) (.c 12#64))
  let e2 : E := (.bin .add e0 e1)
  let e3 : E := (.bin .sltu e2 (.c 12#64))
  ⟨⟨{ RegFile.init with r6 := (.bin .divu (.reg .x4) (.c 12#64)), r7 := e2, r8 := e3, r27 := e1 }, [], []⟩, (.ite .ne e3 (.c 0#64) (.c 0x1028#64) (.c 0x1024#64)), .branch, 9, 15⟩
theorem group : (symRun {} groupCode 4096#64 9) = some group.res := by rfl
abbrev full.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 12#64) }, [], []⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem full : (symRun {} fullCode 4096#64 1) = some full.res := by rfl
abbrev prepare.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.c 0x4000#64), r20 := (.bin .or (.bin .sll (.reg .x6) (.c 16#64)) (.c 0x3001#64)), r21 := (.c 0x10000000#64), r22 := (.bin .add (.reg .x7) (.c 1#64)) }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 40#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 24#64⟩, (.ld (.c 24#64))), (⟨(some (.reg .x10)), 16#64⟩, (.ld (.c 16#64)))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .ne ⟨none, 24#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .valid ⟨(some (.reg .x10)), 16#64⟩ 8]⟩, (.c 0x103c#64), .fuel, 15, 15⟩
theorem prepare : (symRun { noAlias := true } prepareCode 4096#64 15) = some prepare.res := by rfl

def size (g : Nat) := min 12 (412 - 12*g)
def header (g j : Nat) := packHdr0 TAG_PRF 0 3 g j 0 0

structure Seed (s : MachineState) (seed : BitVec 128) : Prop where
  lo : s.getMem 16 = seed.extractLsb' 0 64
  hi : s.getMem 24 = seed.extractLsb' 64 64

theorem Seed.of_words {s : MachineState} {seed : BitVec 128}
    (h : s.getMem 24 ++ s.getMem 16 = seed) : Seed s seed := by
  subst seed
  constructor
  · exact BitVec.extractLsb'_append_eq_right.symm
  · exact BitVec.extractLsb'_append_eq_left.symm

/-- The loop-head registers shared by all 35 groups. -/
structure Ready (p : Word) (s : MachineState) (g : Nat) : Prop where
  pc : s.pc = p + 28
  dst : s.getReg .x3 = BitVec.ofNat 64 (0x80000 + 72*(12*g))
  leaf : s.getReg .x4 = BitVec.ofNat 64 (12*g)
  zero : s.getReg .x5 = 0
  src : s.getReg .x10 = 0x2000
  bytes : s.getReg .x11 = 64
  divisor : s.getReg .x26 = 131
  tree : s.getMem 0x2008 = 0

variable {im : Image} {p : Word} {s t : MachineState} {g : Nat} {seed : BitVec 128}

theorem start (hc : CodeAt im p code) (pc : s.pc = p) (tree : s.getReg .x11 = 0) :
    ∃ t, Steps im s 7 7 t ∧ Ready p t 0 ∧
      RegsPreserved [.x3, .x4, .x5, .x10, .x11, .x26] s t ∧
      ∀ a, a ≠ 0x2008 → t.getMem a = s.getMem a := by
  have atStart : CodeAt im p enterCode := by
    simpa [enterCode] using CodeAt.sub hc 0 7 (by decide)
  have run := symRun_reloc enter rfl atStart s pc trivial
  refine ⟨_, run, ⟨bv_reloc_eq p _ _ rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    SymState.regsPreserved rfl s _, fun a ha => ?_⟩
  · exact tree
  · change (if a = 0x2008 then s.getReg .x11 else s.getMem a) = _
    rw [if_neg ha]

/-- A full group executes one extra instruction to cap its length. -/
def capStep (g : Nat) := if g = 34 then 0 else 1

/-- Check DIVU, REMU, the short-group branch and the assembled first
header at each possible group index. -/
private theorem arithmetic : ∀ g < 35,
    let x := BitVec.ofNat 64 (12*g)
    rv64_divu x 12#64 = BitVec.ofNat 64 g ∧ rv64_remu x 12#64 = 0#64 ∧
    ((if (412#64 - x).ult 12#64 then (1 : Word) else 0) != 0#64) = decide (g = 34) ∧
    (if g = 34 then 412#64 - x else 12) = BitVec.ofNat 64 (size g) ∧
    ((BitVec.ofNat 64 g <<< (16 : Nat)) ||| 12289#64) = header g 0 := by decide +kernel

private structure Sized (p : Word) (s t : MachineState) (g : Nat) : Prop where
  pc : t.pc = p + 68
  index : t.getReg .x6 = BitVec.ofNat 64 g
  length : t.getReg .x7 = BitVec.ofNat 64 (size g)
  position : t.getReg .x27 = 0
  regs : RegsPreserved [.x6, .x7, .x8, .x27] s t
  mem : ∀ a, t.getMem a = s.getMem a

private theorem group_run (hc : CodeAt im p code) (ready : Ready p s g) (hg : g < 35) :
    ∃ t, Steps im s (9 + capStep g) (15 + capStep g) t ∧ Sized p s t g := by
  obtain ⟨div, modulo, last, len, -⟩ := arithmetic g hg
  have run := symRun_reloc group rfl (CodeAt.sub hc 7 9 (by decide)) s ready.pc trivial
  let u := group.res.st.toState s (group.res.pc.eval s + (p + 28 - 4096))
  have r : RegsPreserved [.x6, .x7, .x8, .x27] s u := SymState.regsPreserved rfl s _
  have m : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x6 : u.getReg .x6 = BitVec.ofNat 64 g := by
    change rv64_divu (s.getReg .x4) 12 = _
    rwa [ready.leaf]
  have x27 : u.getReg .x27 = 0 := by
    change rv64_remu (s.getReg .x4) 12#64 = _
    rwa [ready.leaf]
  have pc : u.pc = if g = 34 then p + 68 else p + 64 := by
    simp only [u, SymState.toState_pc, group.res, E.eval, BinOp.eval, CmpOp.eval,
      ready.leaf, modulo, BitVec.add_zero, last, decide_eq_true_eq]
    split <;> exact bv_reloc_off p 28 _ _ (by decide)
  by_cases eq : g = 34
  · rw [if_pos eq] at pc len
    simp only [capStep, if_pos eq]
    refine ⟨u, run, pc, x6, ?_, x27, r, m⟩
    change 412#64 - s.getReg .x4 + rv64_remu (s.getReg .x4) 12#64 = _
    rwa [ready.leaf, modulo, BitVec.add_zero]
  · rw [if_neg eq] at pc len
    simp only [capStep, if_neg eq]
    have more := symRun_reloc full rfl (CodeAt.sub hc 16 1 (by decide)) u pc trivial
    have run' : Steps im s 9 15 u := run
    exact ⟨_, run'.trans more, bv_reloc_off p _ _ _ (by simp [full.res, E.eval]), x6, len, x27,
      r.trans (SymState.regsPreserved (clob := [.x7]) rfl u _) (fun _ h => h) (by decide), m⟩

/-- The part of the request packet that is invariant across HASH calls. -/
structure Packet (s : MachineState) (seed : BitVec 128) : Prop where
  tree : s.getMem 0x2008 = 0
  lo : s.getMem 0x2010 = seed.extractLsb' 0 64
  hi : s.getMem 0x2018 = seed.extractLsb' 64 64
  pad₀ : s.getMem 0x2020 = 0
  pad₁ : s.getMem 0x2028 = 0
  pad₂ : s.getMem 0x2030 = 0
  pad₃ : s.getMem 0x2038 = 0

def dst (i : Nat) := BitVec.ofNat 64 (0x4000 + 32*i)

/-- The next query has index j. The remaining count r includes this query. -/
structure Calling (p : Word) (s : MachineState) (seed : BitVec 128) (g j r : Nat) : Prop where
  pc : s.pc = p + 128
  zero : s.getReg .x5 = 0
  src : s.getReg .x10 = 0x2000
  bytes : s.getReg .x11 = 64
  out : s.getReg .x12 = dst j
  tag : s.getReg .x20 = header g j
  delta : s.getReg .x21 = 0x10000000
  remaining : s.getReg .x22 = BitVec.ofNat 64 r
  packet : Packet s seed

def setupClob : List Reg := [.x6, .x7, .x8, .x12, .x20, .x21, .x22, .x27]

structure Prepared (p : Word) (s t : MachineState) (seed : BitVec 128) (g : Nat) : Prop where
  call : Calling p t seed g 0 (size g + 1)
  length : t.getReg .x7 = BitVec.ofNat 64 (size g)
  position : t.getReg .x27 = 0
  regs : RegsPreserved setupClob s t
  mem : ∀ a : Word, (a.toNat < 0x2010 ∨ 0x2040 ≤ a.toNat) → t.getMem a = s.getMem a

theorem setup_run (hc : CodeAt im p code) (ready : Ready p s g) (hg : g < 35) (sk : Seed s seed) :
    ∃ t, Steps im s (24 + capStep g) (30 + capStep g) t ∧ Prepared p s t seed g := by
  obtain ⟨u, init, sz⟩ := group_run hc ready hg
  have src := (sz.regs .x10 (by decide)).trans ready.src
  have ok : prepare.res.obligs u := by
    simp only [Result.obligs, prepare.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, src]
    decide
  have run := symRun_reloc prepare rfl (CodeAt.sub hc 17 15 (by decide)) u sz.pc ok
  have idx := sz.index
  have len := sz.length
  have zero := (sz.regs .x5 (by decide)).trans ready.zero
  have bytes := (sz.regs .x11 (by decide)).trans ready.bytes
  have header0 := (arithmetic g hg).2.2.2.2
  have tag : ((u.getReg .x6 <<< (16 : Nat)) ||| 12289#64) = header g 0 := by rwa [idx]
  have count : u.getReg .x7 + 1#64 = BitVec.ofNat 64 (size g + 1) := by rw [len, bv_ofNat_add]
  have endRun : Steps im u 15 15 _ := run
  refine ⟨_, (init.trans endRun).of_eq (by omega) (by omega), ⟨bv_reloc_off p _ _ _ (by simp [prepare.res, E.eval]),
    zero, src, bytes, rfl, tag, rfl, count, ?_⟩, sz.length, sz.position,
    sz.regs.trans (SymState.regsPreserved (clob := [.x12,.x20,.x21,.x22]) rfl u _)
      (by decide) (by decide), ?_⟩
  · constructor <;>
      simp only [SymState.toState_getMem, prepare.res, memEval, Addr.eval, E.eval, src]
    all_goals first | exact (sz.mem _).trans ready.tree | exact (sz.mem _).trans sk.lo |
      exact (sz.mem _).trans sk.hi | rfl
  · intro a ha
    simp only [SymState.toState_getMem, prepare.res, memEval, Addr.eval, E.eval, src]
    split_ifs with h <;> first | exact sz.mem _ | subst a; exact absurd ha (by decide)

end Alias29.U2752.TreeLeaf
