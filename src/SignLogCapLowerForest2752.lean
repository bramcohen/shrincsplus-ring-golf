import SignLogCapLowerDirection2752
import SignLogCapLowerAccount2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Signer.Scan.Attached (Layer lower)
open Signer.Scan.Attached.Route (row depth)
open Uniform2752.Digest (Place)
open LowerFrames (count)
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 1800000

variable {l : Layer} {s : MachineState} {a : Account} {p : Place}
    {j n : Nat} {x : Word} {q : Word × Word}

def Occupied (l : Layer) (a : Account) (j : Nat) (x : Word) :=
  live l j (a.len j) x

def Both (l : Layer) (a : Account) (j : Nat) (q : Word × Word) :=
  Occupied l a (2*j) q.1 ∧ Occupied l a (2*j+1) q.2

structure Forest (l : Layer) (a : Account) (s : MachineState) : Prop where
  valid : Account.Valid l a
  links : ∀ j, 2 ≤ j → j < count l / 2 → ∀ x, Occupied l a j x →
    Both l a j (Lower.children s x)

theorem Occupied.cell (aok : Account.Valid l a) (lo : 2 ≤ j) (hi : j < count l)
    (here : Occupied l a j x) : Lower.Cell x ∧ 0xc0000 ≤ x.toNat := by
  have room := room_live hi (aok.length _ lo hi) here
  have bounds := room.bounds hi
  exact ⟨⟨by omega,by omega,room.align⟩,bounds.1⟩

theorem Both.next (le : n+1 ≤ depth p l)
    (both : Both l a (indexAt p l (n+1)) q) :
    Occupied l a (indexAt p l n) (pick p l (n+1) q) := by
  simp only [index_step p l le,pick,direction p l le]
  split
  next zero => rw [zero,Nat.add_zero]; exact both.1
  next nz =>
    have one : (route p l / 2^(n+1))%2 = 1 := by omega
    rw [one]; exact both.2

theorem Forest.linked_at (f : Forest l a s) (le : n ≤ depth p l)
    (both : Both l a (indexAt p l n) q) : Linked p l s n q := by
  induction n generalizing q with
  | zero =>
    have range := index_range p l le
    exact .tip ⟨(Occupied.cell f.valid (by omega) (by omega) both.1).1,
      (Occupied.cell f.valid (by omega) (by omega) both.2).1⟩
  | succ n ih =>
    have range := index_range p l le
    have cur := both.next le
    have lo : 2 ≤ indexAt p l n := by rw [index_step p l le]; omega
    have high := (index_range p l (n := n) (by omega)).2
    have rest := f.links _ lo high _ cur
    exact .join ⟨(Occupied.cell f.valid (by omega) (by omega) both.1).1,
      (Occupied.cell f.valid (by omega) (by omega) both.2).1⟩
      (Occupied.cell f.valid lo (by omega) cur).2 (ih (by omega) rest)

theorem Forest.linked (f : Forest l a s) (p : Place) (both : Both l a 1 q) :
    Linked p l s (depth p l) q :=
  f.linked_at le_rfl (by rw [index_root]; exact both)

#print axioms Forest.linked
end Alias29.U2752.LogHeap.Meter
