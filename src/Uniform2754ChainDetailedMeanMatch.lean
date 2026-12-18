import Uniform2754ChainDetailedPages
import Uniform2754ChainDetailedMean
import Uniform2754ChainCompactStoreRoot
namespace Uniform2754.ChainDetailed.Mean
open Short2755.Primary.RootGame.Alias29
open Reentry Contacts ChainCompact.Page.Dataset
set_option maxHeartbeats 70000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 65536

def full (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => full p n && p n

theorem fullOK {p : ℕ → Bool} {n : ℕ} (ok : full p n = true) {i : ℕ} (h : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [full,Bool.and_eq_true] at ok
    by_cases e : i=n
    · exact e.symm ▸ ok.2
    exact ih ok.1 (by omega)

def cells (u : ℕ) := full (fun i => full
  (fun r => initialInt ChainCompact.Page.Dataset.root u (i+1) 0 r == v u (i+1) r) (i+2)) 28

theorem page16 : cells 16 = true := by decide +kernel
theorem page32 : cells 32 = true := by decide +kernel
theorem page64 : cells 64 = true := by decide +kernel

theorem aligned : Match ChainCompact.Page.Dataset.root v 0 := by
  intro k i r hr
  have h : cells (Event.width k) = true := by
    fin_cases k
    · exact page16
    · exact page32
    · exact page64
  exact eq_of_beq (fullOK (fullOK h i.isLt) (Nat.lt_succ_of_le hr))
#print axioms aligned
end Uniform2754.ChainDetailed.Mean
