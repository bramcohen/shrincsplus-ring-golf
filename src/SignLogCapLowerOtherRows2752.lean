import SignLogCapLowerRest2752
import SignLogCapLowerFrameResume2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (leaf_index)
open LogHeads.Append (pointer)
open LowerFrames (base addr_nat count_le w)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr incWord)
open WordMem
variable {l : Layer} {a b : Account} {s t : MachineState} {i j step r v : Nat} {x : Word}

def Others (l : Layer) (a : Account) (s : MachineState) (i : Nat) :=
  ∀ j ∈ below l, j ≠ i → Rest l a s j

def AllRows (l : Layer) (a : Account) (s : MachineState) :=
  ∀ j ∈ below l, Rest l a s j

theorem all_empty (read : ∀ j, 1 ≤ j → j < count l → Fields l j s) :
    AllRows l Account.empty s := by
  intro j hj
  have h := Finset.mem_Ico.mp hj
  have hi : j < count l := by omega
  exact .inl ⟨0,control_empty (read j (by omega) hi) hi,Lengths.initial j,rfl⟩

theorem AllRows.others (all : AllRows l a s) (i : Nat) : Others l a s i :=
  fun j hj _ => all j hj

theorem Others.restore (all : Others l a s i) (row : Rest l a s i) : AllRows l a s := by
  intro j hj
  by_cases e : j = i
  · exact e.symm ▸ row
  · exact all j hj e

theorem Others.scan (all : Others l a s i) (hi : i < count l)
    (ptr : s.getReg .x4 = addr i) (chg : Changed s t x) (v : Nat) :
    Others l (a.scan i v) t i := by
  intro j hj ne
  have h := Finset.mem_Ico.mp hj
  refine (all j hj ne).move ?_ (fun _ _ => rfl) ?_
  · apply chg.keep
    rw [stateAddr,ptr]
    intro eq
    exact ne (offset_eq (by omega : j < count l) hi (by decide) (by decide) eq).1
  · simp only [Account.scan,if_neg ne]

theorem Returned.control (out : Returned l s t) (hi : i < count l)
    (ptr : s.getReg .x4 = addr i) (hj : j < count l) :
    t.getMem (addr j+24) = s.getMem (addr j+24) := by
  have high := hj.trans_le (count_le l)
  apply out.mem
  · unfold Untouched OffArena
    rw [offset_num hj (by decide : (24 : Word).toNat < 64),base,show (24 : Word).toNat = 24 by rfl]
    omega
  · rw [ptr]
    intro e
    have bad := (offset_eq hj hi (by decide : (24 : Word).toNat < 64)
      (by decide : (0#64).toNat < 64) (e.trans (BitVec.add_zero _).symm)).2
    exact absurd bad (by decide)

theorem AllRows.returned (all : AllRows l a s) (out : Returned l s t)
    (hi : i < count l) (ptr : s.getReg .x4 = addr i) :
    Others l (a.bump i) t (i/2) := by
  intro j hj ne
  have := Finset.mem_Ico.mp hj
  refine (all j hj).move (out.control hi ptr (by omega)) ?_ rfl
  intro k parent
  have diff : k ≠ i := by omega
  simp [Account.bump,diff]

#print axioms all_empty
#print axioms Others.scan
#print axioms Returned.control
#print axioms AllRows.returned
end Alias29.U2752.LogHeap.Meter
