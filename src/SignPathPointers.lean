import SignPathCallback

/-! Reconstruct the final descent from the pair at the offer site
and the two packed child pointers at offset 16 in each selected entry. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Lower (Pairs children Cell)
open Stores.OwnerOffer (Entry Pair regs)
open OwnerPath (top chosen sibling bit)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-- Number the pairs in the order in which the machine visits them. -/
def follow (k : Fin 4) (r : Nat) (s : MachineState) : Nat → Word × Word
  | 0 => (s.getReg .x17,s.getReg .x18)
  | i+1 =>
    let pair := follow k r s i
    children s (if bit r (top (owner k)-i) = 0 then pair.1 else pair.2)

/-- Index by the bit of the selected owner row, as in the path loop. -/
def observed (k : Fin 4) (r : Nat) (s : MachineState) : Pairs :=
  fun j => follow k r s (top (owner k)-j)

/-- Both words in each link are pointers into the owner's list area. -/
def Linked (k : Fin 4) (r : Nat) (s : MachineState) :=
  ∀ j, j < top (owner k) →
    Entry (observed k r s j).1 ∧ Entry (observed k r s j).2

variable {k : Fin 4} {r : Nat} {s : MachineState} {j : Nat}

theorem observed_top (k : Fin 4) (r : Nat) (s : MachineState) :
    observed k r s (top (owner k)) = (s.getReg .x17,s.getReg .x18) := by
  rw [observed,Nat.sub_self,follow]

theorem observed_next (hj : j < top (owner k)) :
    children s (chosen r (j+1) (observed k r s)) = observed k r s j := by
  have step : top (owner k)-j = top (owner k)-(j+1)+1 := by omega
  change _ = follow k r s (top (owner k)-j)
  rw [step,follow,show top (owner k)-(top (owner k)-(j+1)) = j+1 by omega]
  rfl

theorem Linked.both (links : Linked k r s) (pair : Pair (regs s)) (hj : j ≤ top (owner k)) :
    Entry (chosen r j (observed k r s)) ∧ Entry (sibling r j (observed k r s)) := by
  have both : Entry (observed k r s j).1 ∧ Entry (observed k r s j).2 := by
    rcases lt_or_eq_of_le hj with lt|eq
    · exact links j lt
    rw [eq,observed_top]
    exact pair
  rw [chosen,sibling]
  split
  · exact both
  · exact both.symm

private theorem cell {x : Word} (e : Entry x) : Cell x := by
  unfold Entry at e
  exact ⟨by omega,by omega,e.2.2⟩

theorem Linked.trail (links : Linked k r s) (pair : Pair (regs s)) :
    OwnerPath.Trail (owner k) r (observed k r s) s :=
  ⟨fun _ hj => cell (links.both pair hj).1,
    fun _ hj => cell (links.both pair hj).2,fun _ hj => observed_next hj⟩

theorem Linked.high (links : Linked k r s) (pair : Pair (regs s)) (hj : j < top (owner k)) :
    0x100070 ≤ (chosen r (j+1) (observed k r s)).toNat :=
  le_trans (by decide : 0x100070 ≤ 0x104000) (links.both pair (j := j+1) hj).1.1

theorem Linked.separated (links : Linked k r s) (pair : Pair (regs s)) :
    Separated k r (observed k r s) := by
  intro i hi
  exact .inr (le_trans (by decide : 0x100070 ≤ 0x104000) (links.both pair hi).2.1)

end Alias29.U2752.Signer.Scan.PathWire
