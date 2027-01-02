import TopHashReply
import JoinLabelWords

/-! Store one fresh HT3 list entry after reducing the HASH reply.
The destination is the node's END and the label uses the parent's
modulus. Stop at the start of the twin scan. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1600000

abbrev store.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x4))
  let e1 : E := (.un (.ld .wu 4) e0)
  let e2 : E := (.bin .add (.reg .x4) (.c 16#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.un (.ld .wu 4) e3)
  let e5 : E := (.bin .add e4 (.c 8#64))
  let e6 : E := (.ld e5)
  let e7 : E := (.un (.ld .wu 4) e6)
  let e8 : E := (.bin .remu (.reg .x13) e7)
  ⟨⟨{ RegFile.init with r8 := e1, r9 := e7, r16 := (.un (.ld .wu 0) e0), r19 := e8 }, [(⟨(some e1), 24#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add e1 (.c 24#64))) (.bin .remu (.bin .add (.bin .mul (.bin .remu (.bin .add (.bin .remu (.c 0xffffffffffffffff#64) e7) (.c 1#64)) e7) (.reg .x14)) e8) e7)) (.c 0#64))), (⟨(some e1), 16#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add e1 (.c 16#64))) (.reg .x17)) (.reg .x18))), (⟨(some e1), 8#64⟩, (.reg .x15)), (⟨(some e1), 0#64⟩, (.reg .x13))], [.ne ⟨(some (.reg .x4)), 0#64⟩ ⟨(some e1), 0#64⟩, .ne ⟨(some (.reg .x4)), 0#64⟩ ⟨(some e1), 8#64⟩, .ne ⟨(some (.reg .x4)), 0#64⟩ ⟨(some e1), 16#64⟩, .ne ⟨(some (.reg .x4)), 0#64⟩ ⟨(some e1), 24#64⟩, .valid ⟨(some (.reg .x4)), 0#64⟩ 4, .valid ⟨(some e1), 28#64⟩ 4, .valid ⟨(some e1), 24#64⟩ 4, .ne ⟨(some e4), 8#64⟩ ⟨(some e1), 0#64⟩, .ne ⟨(some e4), 8#64⟩ ⟨(some e1), 8#64⟩, .ne ⟨(some e4), 8#64⟩ ⟨(some e1), 16#64⟩, .align8 e4, .valid ⟨(some e4), 12#64⟩ 4, .ne ⟨(some (.reg .x4)), 16#64⟩ ⟨(some e1), 0#64⟩, .ne ⟨(some (.reg .x4)), 16#64⟩ ⟨(some e1), 8#64⟩, .ne ⟨(some (.reg .x4)), 16#64⟩ ⟨(some e1), 16#64⟩, .valid ⟨(some (.reg .x4)), 20#64⟩ 4, .valid ⟨(some e1), 20#64⟩ 4, .align8 e1, .valid ⟨(some e1), 16#64⟩ 4, .valid ⟨(some e1), 8#64⟩ 8, .valid ⟨(some e1), 0#64⟩ 8, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 4#64⟩ 4]⟩, (.c 0x1048#64), .fuel, 18, 33⟩
theorem store : (symRun {noAlias := true} ((code.drop 59).take 18) 4096 18) = some store.res := by rfl

def slot (s : MachineState) := (extractWord32 (s.getMem (s.getReg .x4)) 1).zeroExtend 64
def start (s : MachineState) := (extractWord32 (s.getMem (s.getReg .x4)) 0).zeroExtend 64
def parent (s : MachineState) :=
  (extractWord32 (s.getMem (s.getReg .x4 + 16)) 1).zeroExtend 64
def modulus (s : MachineState) :=
  (extractWord32 (s.getMem (parent s + 8)) 1).zeroExtend 64

structure Space (s : MachineState) : Prop where
  nodeFrame : Span (s.getReg .x4) 64
  parentFrame : Span (parent s) 64
  dest : Span (slot s) 32
  nodeBefore : (s.getReg .x4).toNat + 64 ≤ (slot s).toNat
  parentBefore : (parent s).toNat + 64 ≤ (slot s).toNat

variable {s t u : MachineState} {im : Image} {base : Word}
  {a : BitVec 256} {l r : Word} {m : Nat}

private theorem separate {p q : Word} (hp : Span p 64) (hq : Span q 32)
    (ord : p.toNat + 64 ≤ q.toNat) (i j : Word) (hi : i.toNat < 64) (hj : j.toNat < 32) :
    p + i ≠ q + j := by
  have hpEnd := hp.hi
  have hqEnd := hq.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  intro h
  have eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_add_of_lt (by omega), BitVec.toNat_add_of_lt (by omega)] at eq
  omega

def coeff (d : Word) := rv64_remu (rv64_remu 0xffffffffffffffff d + 1) d
def residue (d x y : Word) := rv64_remu (coeff d * y + rv64_remu x d) d

/-- The code constructs the weight of the high limb without a 65-bit constant. -/
theorem coeff_eq (fit : Fits m) : coeff (divisor m) = weight m := by
  apply BitVec.eq_of_toNat_eq
  rw [coeff, rem_val fit, BitVec.toNat_add, rem_val fit, weight, BitVec.toNat_ofNat]
  have bound := (Nat.mod_lt (0xffffffffffffffff : Word).toNat fit.1).trans_le fit.2.1
  have lim := fit.2.2
  change (_ + 1) % 2^64 % m = _
  rw [Nat.mod_eq_of_lt (by omega : (0xffffffffffffffff : Word).toNat % m + 1 < 2^64),
    Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : 2^64 % m < 2^64)]
  rfl

theorem residue_eq (fit : Fits m) (a : BitVec 256) :
    (residue (divisor m) (a.extractLsb' 0 64) (mid a)).toNat = a.toNat % 2^120 % m := by
  rw [residue, coeff_eq fit, BitVec.add_comm, ← low_val]
  exact compute_val fit (.inr rfl) a

def stored (s : MachineState) (b : Word) := store.res.st.toState s (b+308)

/-- An aligned entry occupies four doublewords, including the two
paired 32-bit fields sharing each of the final two doublewords. -/
structure Entry (s u : MachineState) (a : BitVec 256) (l r : Word) (m : Nat) : Prop where
  out : u.getReg .x8 = slot s
  scan : u.getReg .x16 = start s
  lo : u.getMem (slot s) = a.extractLsb' 0 64
  hi : u.getMem (slot s + 8) = high a
  left : extractWord32 (u.getMem (slot s + 16)) 0 = l.truncate 32
  right : extractWord32 (u.getMem (slot s + 16)) 1 = r.truncate 32
  label : (extractWord32 (u.getMem (slot s + 24)) 0).toNat = a.toNat % 2^120 % m
  twin : extractWord32 (u.getMem (slot s + 24)) 1 = 0
  kept : RegsPreserved [.x8,.x9,.x16,.x19] s u
  mem : ∀ p : Word, p.toNat < (slot s).toNat ∨ (slot s).toNat + 32 ≤ p.toNat →
    u.getMem p = s.getMem p

theorem Space.valid (space : Space s) : store.res.obligs s := by
  simp only [Result.obligs, store.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, UnOp.eval,
    BinOp.eval, LoadKind.fromWord]
  have n := separate space.nodeFrame space.dest space.nodeBefore
  have p := separate space.parentFrame space.dest space.parentBefore
  have nv := space.nodeFrame.valid
  have pv := space.parentFrame.valid
  have dv := space.dest.valid
  refine ⟨n 0 0 ?_ ?_, n 0 8 ?_ ?_, n 0 16 ?_ ?_, n 0 24 ?_ ?_,
    nv 0 4 ?_ ?_ ?_, dv 28 4 ?_ ?_ ?_, dv 24 4 ?_ ?_ ?_,
    p 8 0 ?_ ?_, p 8 8 ?_ ?_, p 8 16 ?_ ?_, space.parentFrame.align, pv 12 4 ?_ ?_ ?_,
    n 16 0 ?_ ?_, n 16 8 ?_ ?_, n 16 16 ?_ ?_, nv 20 4 ?_ ?_ ?_,
    dv 20 4 ?_ ?_ ?_, space.dest.align, dv 16 4 ?_ ?_ ?_, dv 8 8 ?_ ?_ ?_, dv 0 8 ?_ ?_ ?_,
    space.nodeFrame.align, nv 4 4 ?_ ?_ ?_⟩ <;> decide

theorem Space.steps_shared (space : Space s) (block : PairBlock im base) (pc : s.pc = base+236) :
    Steps im s 18 33 (stored s base) := by
  have run := symRun_reloc store rfl block.store s pc space.valid
  rw [bv_reloc_off _ _ _ 308 (by simp [store.res, E.eval])] at run
  exact run

theorem Space.steps (space : Space s) (block : CodeAt im base code) (pc : s.pc = base+236) :
    Steps im s 18 33 (stored s base) :=
  space.steps_shared (.full block) pc

#print axioms coeff_eq
#print axioms residue_eq
#print axioms Space.steps
end Alias29.U2752.TopHash
