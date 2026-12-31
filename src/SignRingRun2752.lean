import Alias29RvPath
import Mathlib.Tactic.Eval
import Alias29StartBase
import Alias29Sections
import SignImage2752
import PaidSignPaths
import EvaluatedHashStep

/-! Execution of the ordinary ring rows of the 2,752-byte signer.
The source indices below refer to CODE_bgs_sign. The last two
instructions are specific to the transition to the short rows. -/
namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images (unpack)
open Alias29.Images.Sections (CODE_bgs_sign)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

def code : List (BitVec 32) :=
  ((unpack 32 270 CODE_bgs_sign).drop 63).take 153 ++ [0x00200c93, 0xd994fce3]

set_option maxRecDepth 20000 in
theorem code_at : CodeAt image 0x6a8c code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def w (i : Nat) := BitVec.ofNat 64 i
def pc (i : Nat) := 0x6a8c#64 + w (4*(i-63))
def part (i n : Nat) := (code.drop (i-63)).take n

theorem here (i n : Nat) (fits : i-63+n ≤ 155) : CodeAt image (pc i) (part i n) :=
  CodeAt.sub code_at (i-63) n fits

variable {s t u : MachineState} {h : Hash} {b c : Nat}

/-- Actual execution with a fixed HASH answer function. Every ECALL in
these rows consumes one block. There is no early halt or fault case. -/
inductive Run (h : Hash) : MachineState → MachineState → Nat → Prop where
  | steps {s t : MachineState} {i o : Nat} (st : Steps image s i o t) : Run h s t 0
  | hash {s : MachineState} (op : fetch image s = some (.base .ECALL))
      (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true)
      (one : (hashInput s).blocks = 1) : Run h s (writeHash s (h (hashInput s))) 1
  | trans {s t u : MachineState} {b c : Nat} (first : Run h s t b) (next : Run h t u c) :
      Run h s u (b + c)

theorem Run.piece {post : MachineState → Prop} (r : Run h s t b) (ok : post t) :
    PaidSign.Piece image h post s b := by
  induction r generalizing post with
  | steps st => exact ⟨_, .steps st (.next ok)⟩
  | hash op mode valid one =>
    rw [← one, ← Nat.add_zero (hashInput _).blocks]
    exact ⟨0, .hash op mode valid (.next ok)⟩
  | @trans _ t _ _ _ _ _ ih tail =>
    refine (ih (post := Eq t) rfl).bind ?_
    rintro _ rfl
    exact tail ok

theorem Run.execute (r : Run h s t b) :
    ∃ k c, ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+k) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel t)).charge c b := by
  induction r with
  | @steps _ _ i o st =>
    refine ⟨i,o,fun fuel => ?_⟩
    rw [st.execute fuel, evalWithAnswerFn_map]
  | hash op mode valid one =>
    refine ⟨1,ORACLE_QUERY_RISCV_CYCLES, fun fuel => ?_⟩
    rw [evaluated_hash_step h fuel op mode valid, one, Nat.mul_one]
  | @trans _ _ _ b c _ _ ih tail =>
    obtain ⟨i,x,r⟩ := ih
    obtain ⟨j,y,q⟩ := tail
    refine ⟨j+i,x+y,fun fuel => ?_⟩
    rw [← Nat.add_assoc, r, q, charge_charge]

structure Port (s : MachineState) : Prop where
  mode : s.getReg .x5 = 0
  input : s.getReg .x10 = 4096
  len : s.getReg .x11 = 64
  output : s.getReg .x12 = 4160

def answer (h : Hash) (s : MachineState) := writeHash s (h (hashInput s))

theorem call (op : fetch image s = some (.base .ECALL)) (p : Port s) (h : Hash) :
    Run h s (answer h s) 1 := by
  refine .hash op p.mode ?_ ?_
  · rw [hashArgumentsValid,p.input,p.len,p.output]
    decide
  · rw [hashInput,p.len]; rfl

/-- Only the HASH port, selected path slots and two alternating row
buffers may change. Addresses are word starts. -/
abbrev Safe (a : Word) := a.toNat < 4096 ∨ a = 4096 ∨ a = 4112 ∨ 4192 ≤ a.toNat ∧ a.toNat < 8192 ∨
    9696 ≤ a.toNat ∧ a.toNat < 0xa8000 ∨ 0xc8040 ≤ a.toNat
def Frame (s t : MachineState) := ∀ a, Safe a → t.getMem a = s.getMem a

theorem Frame.trans (f : Frame s t) (g : Frame t u) : Frame s u :=
  fun a ha => (g a ha).trans (f a ha)

theorem answer_frame (p : Port s) (h : Hash) : Frame s (answer h s) := by
  intro a ha
  rw [answer,writeHash,p.output]
  simp only [MachineState.getMem_setPC,MachineState.writeWords]
  rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd ha (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd ha (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd ha (by decide)),
    MachineState.getMem_setMem_ne (by rintro rfl; exact absurd ha (by decide))]

def scratch := [Reg.x3,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x17,.x18,.x28]

structure Hold (s t : MachineState) : Prop where
  reg : RegsPreserved scratch s t
  mem : Frame s t

theorem Hold.trans (f : Hold s t) (g : Hold t u) : Hold s u :=
  ⟨fun r hr => (g.reg r hr).trans (f.reg r hr), f.mem.trans g.mem⟩

theorem Hold.port (f : Hold s t) (p : Port s) : Port t :=
  ⟨(f.reg _ (by decide)).trans p.mode, (f.reg _ (by decide)).trans p.input,
   (f.reg _ (by decide)).trans p.len, (f.reg _ (by decide)).trans p.output⟩

theorem w_shl (i k : Nat) : w i <<< k = w (i * 2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_mul_mod]

theorem w_add (i j : Nat) : w i + w j = w (i+j) := bv_ofNat_add _ _

#print axioms code_at
#print axioms Run.execute
#print axioms Run.piece
end Alias29.U2752.Signer.Scan.RingRows
