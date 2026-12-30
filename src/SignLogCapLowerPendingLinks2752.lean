import SignLogCapLowerIntervals2752
import SignLogCapLowerExtend2752
import SignLogCapLowerFields2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open OwnerMatched.Meter (pending fields)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1900000

variable {l : Layer} {s t : MachineState} {a : Account} {i j n : ℕ} {x : Word}

theorem Occupied.fits (h : Occupied l a j x) (valid : Account.Valid l a)
    (lo : 2 ≤ j) (hi : j < count l) : (x.truncate 32).zeroExtend 64 = x :=
  ((room_live hi (valid.length j lo hi) h).fits hi).1

theorem pending_keeps (valid : Account.Valid l a) (hi : i < count l)
    (lt : a.len i < capacity l i) (pos : TopHash.slot s = record l i (a.len i))
    (space : TopHash.Space s) : KeepsLinks l a s (pending l s) := by
  rintro j lo h x ⟨k,hk,rfl⟩
  have bound : j < count l := by omega
  have old := hk.trans_le (valid.length j lo bound)
  have gap := record_gap bound hi old lt (by
    by_cases eq : j = i
    · subst j; exact .inr hk.ne
    exact .inl eq)
  apply OwnerMatched.Meter.away l space
  rw [pos,(room_live bound old (latest l j k)).middle bound]
  omega

theorem pending_children (l : Layer) (s : MachineState)
    (left : ((s.getReg .x17).truncate 32).zeroExtend 64 = s.getReg .x17)
    (right : ((s.getReg .x18).truncate 32).zeroExtend 64 = s.getReg .x18) :
    Lower.children (pending l s) (TopHash.slot s) = (s.getReg .x17,s.getReg .x18) := by
  have ne : TopHash.slot s + 16 ≠ TopHash.slot s + 24 := by
    rw [Ne,BitVec.add_right_inj]; decide
  unfold Lower.children
  rw [fields,if_neg ne,if_pos rfl]
  simp only [(extractWord32_replaceWord32_other _ _).2,
    (extractWord32_replaceWord32_same _ _).1,(extractWord32_replaceWord32_same _ _).2,
    left,right]

theorem pending_both (valid : Account.Valid l a) (lo : 1 ≤ i) (hi : i < count l / 2)
    (both : Both l a i (s.getReg .x17,s.getReg .x18)) :
    Both l a i (Lower.children (pending l s) (TopHash.slot s)) := by
  rw [pending_children l s (Occupied.fits both.1 valid (by omega) (by omega))
    (Occupied.fits both.2 valid (by omega) (by omega))]
  exact both

#print axioms pending_keeps
#print axioms pending_children
#print axioms pending_both
end Alias29.U2752.LogHeap.Meter
