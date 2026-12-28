import Uniform2752JoinVisible

/-! In lazy mode the only mutable frame words are END and the cursor.
In particular, a child still sees its parent's modulus after an update
to the parent's own store. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch.Next (Layout)
open TopBatch (read w small Valid)
open JoinPick (Stable Control)
open JoinBand (Band)
open Signer.Scan.Attached (Layer)
open LowerFrames (base count count_le capacity list_span)
open TopSeek (stateAddr)
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 17000

structure Patch (a : Layer) (i : Nat) (s t : MachineState) : Prop where
  tree : t.getMem 0x2008 = s.getMem 0x2008
  keep : ∀ z, Valid z → (z+4 ≤ 0x2000 ∨ 0x2060 ≤ z) →
    (z+4 ≤ base i ∨ (base i+8 ≤ z ∧ z+4 ≤ base i+24) ∨ base i+32 ≤ z) →
    (z+4 ≤ start a i ∨ start a i+32*capacity a i ≤ z) → read t z = read s z

variable {a : Layer} {i j : Nat} {s t : MachineState}

theorem Patch.of_stable (hi : i < count a) (frame : s.getReg .x4 = w (base i))
    (st : Stable s t (start a i) (capacity a i)) : Patch a i s t := by
  refine ⟨st.tree,?_⟩
  intro z valid lo away sep
  have := count_le a
  have := start_align hi
  have a0 : base i%8 = 0 := by unfold base;omega
  have baseEq : (s.getReg .x4).toNat = base i := by rw [frame,small (by unfold base;omega)]
  have pos : (stateAddr s).toNat = base i+24 := by
    rw [stateAddr,BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat+24 < 2^64;unfold base at baseEq;omega),baseEq]
    rfl
  have addr : (alignToDword (w z)).toNat = z-z%8 := by
    rw [alignToDword_toNat,small (by have := valid.2;omega)]
  have := valid.1
  have old : t.getMem (alignToDword (w z)) = s.getMem (alignToDword (w z)) := by
    apply st.keep
    · omega
    · intro e;rw [e] at addr;omega
    · intro e;rw [e] at addr;omega
    · omega
  rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,old]

theorem Patch.label (h : Patch a i s t) (hi : i < count a) (hj : j < count a) :
    read t (base j+12) = read s (base j+12) := by
  have := count_le a
  have lo : 0xc0000 ≤ start a i := (list_span hi.le).1
  apply h.keep
  · constructor <;> unfold base <;> omega
  all_goals unfold base;omega

theorem Patch.frames (h : Patch a i s t) (hi : i < count a) (hj : j < count a)
    (ne : i ≠ j) : Band s t (base j) (base j+64) := by
  have := count_le a
  have lo : 0xc0000 ≤ start a i := (list_span hi.le).1
  intro z l r v
  apply h.keep z v
  all_goals unfold base at *;omega

theorem Patch.triples (h : Patch a i s t) (hi : i < count a) : Band s t 0x2060 0x92000 := by
  have lo : 0xc0000 ≤ start a i := (list_span hi.le).1
  intro z l r v
  exact h.keep z v (by omega) (.inl (by unfold base;omega)) (.inl (by omega))

theorem Patch.slots (h : Patch a i s t) (hi : i < count a) (hj : j < count a)
    (ne : i ≠ j) : Band s t (start a j) (start a j+32*capacity a j) := by
  have := count_le a
  have lo : 0xc0000 ≤ start a j := (list_span hj.le).1
  intro z l r v
  apply h.keep z v (by omega) (.inr (.inr (by unfold base;omega)))
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have e := separation lt hj
    unfold buffer at e
    omega
  · have e := separation gt hi
    unfold buffer at e
    omega

#print axioms Patch.of_stable
#print axioms Patch.slots
end Alias29.U2752.JoinSweep
