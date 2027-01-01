import SignLogCapChildReserve2752
import SignLogCapTailWord2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Entry)
set_option autoImplicit false

/-- Heap indices start at 2. Extend the installed capacities by zero
beyond the last frame, so the cumulative count stays constant. -/
structure Layout (H : Nat) where
  height : H = 4 ∨ H = 5 ∨ H = 6
  cap : Nat → Nat
  prior : Nat → Nat
  start : prior 2 = 0
  step : ∀ i, 2 ≤ i → prior (i+1) = prior i + cap i
  bound : ∀ i, 2 ≤ i → prior i ≤ slotsF H

namespace Layout
variable {H : Nat} (L : Layout H)

def base (i : Nat) := 0x104000 + 72 * L.prior i
def slot (i j : Nat) := L.base i + 32 * j
def occupiedSpace (x : Word) := ∃ i j, 2 ≤ i ∧ j < L.cap i ∧ x.toNat = L.slot i j

theorem first : L.base 2 = 0x104000 := by simp [base,L.start]

theorem next_base {i : Nat} (hi : 2 ≤ i) :
    L.base (i+1) = L.base i + 72 * L.cap i := by
  unfold base
  rw [L.step i hi]
  omega

theorem ordered {i k : Nat} (hi : 2 ≤ i) (lt : i < k) :
    L.base i + 72 * L.cap i ≤ L.base k := by
  rw [← L.next_base hi]
  induction k, lt using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ k hk ih =>
    rw [L.next_base (by omega : 2 ≤ k)]
    omega

theorem range {i j : Nat} (hi : 2 ≤ i) (hj : j < L.cap i) :
    0x104000 ≤ L.slot i j ∧ L.slot i j + 32 ≤ 0x800000 ∧ L.slot i j % 8 = 0 := by
  have last : 0x104000 + 72 * slotsF H < 0x800000 := by
    rcases L.height with rfl | rfl | rfl
    · exact storage_end.1
    · exact storage_end.2.1
    · exact storage_end.2.2
  have h := L.bound (i+1) (by omega)
  rw [L.step i hi] at h
  unfold slot base
  omega

theorem pool : Pool L.occupiedSpace := by
  constructor
  · rintro x ⟨i,j,hi,hj,e⟩
    unfold Entry
    rw [e]
    exact L.range hi hj
  · rintro x ⟨i,j,hi,hj,ex⟩ y ⟨k,r,hk,hr,ey⟩
    rw [ex,ey]
    unfold slot
    rcases lt_trichotomy i k with lt | rfl | gt
    · have h := L.ordered hi lt
      omega
    · by_cases eq : j = r
      · subst r
        exact Or.inl (BitVec.eq_of_toNat_eq (ex.trans ey.symm))
      · omega
    · have h := L.ordered hk gt
      omega

end Layout
end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
