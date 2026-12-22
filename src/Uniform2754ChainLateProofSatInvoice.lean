import Uniform2754ChainLateProofSatRec
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Each terminal page can use the fine entry or any enclosing coarse
entry. The same choice is used across the four dates of a block. -/
def Invoices (n : ℕ) (S : ℕ → Fin 4 → Sheet) (I : ℕ → Page) : Prop :=
  ∀ b, 8 ≤ b → b ≤ 10 →
    (∀ i age (v : Window), 1 ≤ age → age ≤ 3 → v.k+v.x+v.y+v.z ≤ n →
      (age = 3 ∧ (∑ c : Fin 4, (S b c).kept i v) ≤ (I b).fine i age v) ∨
      ∃ r, v.x+v.y+v.z ≤ r ∧ r ≤ n-v.k ∧
        (∑ c : Fin 4, (S b c).other i v.k r) ≤ (I b).fine i age v) ∧
    (∀ i k, k ≤ n → (∑ c : Fin 4, (S b c).other i k (n-k)) ≤ (I b).pool i k)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
