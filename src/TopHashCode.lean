import Images2752
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1600000
def code : List (BitVec 32) := (Keygen.Image2752.treeWords.drop 206).take 77
theorem keygen : CodeAt (images2752.image .keygen) 0x1480 code :=
 CodeAt.sub Keygen.Image2752.tree_at 206 77 (by decide)
shrincs_block tip := symRun {noAlias := true} (code.take 30) 4096 30
shrincs_block pair := symRun {noAlias := true} ((code.drop 35).take 12) 4096 12
shrincs_block tipTail := symRun {} ((code.drop 31).take 3) 4096 3
shrincs_block pairTail := symRun {} ((code.drop 48).take 1) 4096 1
shrincs_block reduce := symRun {} ((code.drop 49).take 10) 4096 10
structure Span (p : Word) (size : Nat) : Prop where
 lo : 0x2060 ≤ p.toNat
 hi : p.toNat + size ≤ MEMORY_BYTES
 align : p.toNat % 8 = 0
variable {p : Word} {n : Nat}
theorem Span.valid (h : Span p n) (d : Word) (w : Nat)
  (fits : d.toNat + w ≤ n) (aligned : d.toNat % w = 0)
  (width : w = 4 ∨ w = 8) : accessValid (p + d) w = true := by
 obtain ⟨_, hi, al⟩ := h
 have small : MEMORY_BYTES < 2^64 := by decide
 rw [accessValid, rangeValid, BitVec.toNat_add_of_lt (by omega),
  Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
 rcases width with rfl | rfl <;> constructor <;> omega
theorem Span.ne (h : Span p n) (d a : Word)
  (fits : d.toNat ≤ n) (low : a.toNat < 0x2060) : p + d ≠ a := by
 obtain ⟨lo, hi, _⟩ := h
 have small : MEMORY_BYTES < 2^64 := by decide
 intro he
 rw [← he, BitVec.toNat_add_of_lt (by omega)] at low
 omega
structure Ports (s : MachineState) : Prop where
 mode : s.getReg .x5 = 0
 src : s.getReg .x10 = 0x2000
 bytes : s.getReg .x11 = 64
 dst : s.getReg .x12 = 0x2040
 radix : s.getReg .x27 = 131
def triple (s : MachineState) : Word :=
 (extractWord32 (s.getMem (s.getReg .x4 + 40)) 0).zeroExtend 64
structure TipReady (s : MachineState) : Prop extends Ports s where
 nodeFrame : Span (s.getReg .x4) 64
 nodes : Span (triple s) 72
variable {s : MachineState} {im : Image} {base : Word}
theorem TipReady.valid (h : TipReady s) : tip.res.obligs s := by
 simp only [Result.obligs, tip.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, UnOp.eval,
  BinOp.eval, LoadKind.fromWord, h.src]
 have span : Span ((extractWord32 (s.getMem (s.getReg .x4 + 40#64)) (0/4)).zeroExtend 64) 72 :=
  h.nodes
 repeat' with_reducible apply And.intro
 all_goals first
  | with_reducible exact h.nodeFrame.align
  | with_reducible apply span.ne
  | with_reducible apply span.valid
  | with_reducible apply h.nodeFrame.valid
  | skip
 all_goals decide
def tipState (s : MachineState) (b : Word) := tip.res.st.toState s (b+120)
theorem TipReady.prep (h : TipReady s) (block : CodeAt im base code) (pc : s.pc = base) :
  Steps im s 30 30 (tipState s base) := by
 have run := symRun_reloc tip rfl (CodeAt.sub block 0 30 (by decide)) s
  (pc.trans (BitVec.add_zero _).symm) h.valid
 rw [bv_reloc_off _ _ _ 120 (by simp [tip.res, E.eval])] at run
 exact run
structure PairBlock (im : Image) (base : Word) : Prop where
 branch : ∀ s : MachineState, s.pc = base+136 →
  ∃ off, fetch im s = some (.base (.BEQ .x4 .x6 off))
 prepare : CodeAt im (base+140) ((code.drop 35).take 12)
 hash : ∀ s : MachineState, s.pc = base+188 → fetch im s = some (.base .ECALL)
 tail : CodeAt im (base+192) ((code.drop 48).take 1)
 reduce : CodeAt im (base+196) ((code.drop 49).take 10)
 store : CodeAt im (base+236) ((code.drop 59).take 18)
theorem PairBlock.full (h : CodeAt im base code) : PairBlock im base :=
 ⟨fun s pc => ⟨512,(CodeAt.fetch_at h 34 _ rfl s pc).trans rfl⟩,
   CodeAt.sub h 35 12 (by decide),
   fun s pc => (CodeAt.fetch_at h 47 0x73 rfl s pc).trans decode_ecall,
   CodeAt.sub h 48 1 (by decide),CodeAt.sub h 49 10 (by decide),
   CodeAt.sub h 59 18 (by decide)⟩
#print axioms keygen
#print axioms TipReady.prep
end Alias29.U2752.TopHash
