import SignHeadReveals
import SignRingSeekFields

/-! Statement and proofs; built by the lead before landing.

`Earlier k s` asks for the guard field 1, the ring siblings 4 to 47 and the revealed marks 69 to
133. The marks follow from one uniform bound `2^121 * 131` on the revealed records, because the
capacity of every field from 2 to 133 is that number (the last mark is `2^120 * 262`, the same
number). The guard and the ring siblings are supplied as numeric bounds on the packed triples. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

open OwnerFinish (capacity mark_capacity)

variable {old d s : MachineState} {p : Place} {pr : Prior p d s}

theorem guard_capacity (k : Fin 4) : capacity k 1 = 2^121 * 135 := by
  revert k
  decide +kernel

theorem last_capacity (k : Fin 4) : capacity k 133 = 2^121 * 131 := by
  have e : capacity k 133 = 2^120 * 262 := by
    revert k
    decide +kernel
  rw [e]
  decide

theorem mark_capacity_all (k : Fin 4) (i : Nat) (low : 2 ≤ i) (hi : i ≤ 133) :
    capacity k i = 2^121 * 131 := by
  by_cases last : i = 133
  · subst i
    exact last_capacity k
  · have h := mark_capacity k ⟨i-2, by omega⟩
    dsimp only at h
    rwa [show 2+(i-2) = i by omega] at h

theorem field_le_last (l : Layer) {j : Nat} (hj : j < count l) : fieldOf l + j ≤ 133 := by
  cases l <;> simp only [fieldOf, count] at hj ⊢ <;> omega

theorem earlier_of_bounds (w : HeadTrail pr) (k : Fin 4)
    (guard : (PackValue.triple s.mem 1).toNat < capacity k 1)
    (ring : ∀ i, 4 ≤ i → i < 48 → (PackValue.triple s.mem i).toNat < capacity k i)
    (src : ∀ l, ∀ j, j < count l →
      (OwnerCodec.bytes (markValue l (pr.first (lower l)) j)).toNat < 2^121 * 131) :
    Earlier k s := by
  unfold Earlier
  intro i hi
  rcases hi with rfl | ⟨a, b⟩ | ⟨a, b⟩
  · exact guard
  · exact ring i a b
  · apply w.marks_bound k _ i a b
    intro l j hj
    rw [mark_capacity_all k _ (by cases l <;> simp only [fieldOf] <;> omega) (field_le_last l hj)]
    exact src l j hj

#print axioms guard_capacity
#print axioms last_capacity
#print axioms mark_capacity_all
#print axioms earlier_of_bounds
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
