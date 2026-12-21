import Uniform2754ChainLateProofDpBankRows
import Uniform2754ChainLateProofDpBlockPrice

/-! A table of collapsed alphabet columns supplies the price of every closed block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
open Contacts Finset CensusDp
noncomputable section

def bankColumns (banks : ℕ → Bank) : Prop :=
  ∀ b < 11, ∃ row, (banks b).Counts (Paths.radix b) (fun z m => fractionAt b z (unpack m)) row

def bankCost (banks : ℕ → Bank) (l d : List ℕ) (t : ℕ) (last : Bool) : ℚ :=
  bankPrice (banks (t/4)) (l ++ d) (CensusDp.failWord t last)

theorem bankCost_nn (banks : ℕ → Bank) (l d : List ℕ) (t : ℕ) (last : Bool) :
    0 ≤ bankCost banks l d t last := bankPrice_nonneg _ _ _

variable {banks : ℕ → Bank} {n j : ℕ}

theorem bankCost_eq (h : bankColumns banks) (l d : List ℕ) (t : ℕ) (last : Bool)
    (ht : t < 44) (small : ∀ m ∈ l ++ d, m < 16) :
    bankCost banks l d t last = censusPrice l d t last := by
  obtain ⟨row,counts⟩ := h (t/4) (by omega)
  exact counts.price _ _ small

theorem bank_blocks (h : bankColumns banks) (n : ℕ) : BlockIdentity n (bankCost banks) := by
  intro l d t last b eq mask small fail clear perm
  rw [bankCost_eq h l d t last (by omega) small]
  exact census_blocks n l d t last b eq mask small fail clear perm

theorem bank_prices (h : bankColumns banks) (hj : j < 44)
    (A : ℕ → Finset (Fin n)) (off : ∀ u > j, A u = ∅) :
    Prices j A (bankCost banks) := prices_of_blocks hj off (bank_blocks h n)

#print axioms bankCost_eq
#print axioms bank_prices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.StopCover
