import Uniform2754ChainPrefixProofShortRead
import Uniform2754ChainPrefixProofMatRow
import Uniform2754ChainPrefixProofShortBook
import Alias29ContactsPairGatherRead
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

open _root_.Alias29 RapidRank
variable (T L : ℕ) (d : Mask) (neg : Bool)

open _root_.Alias29.Radix

theorem readPolyAll (N R j : ℕ) (f : ℕ → ℕ) (h : poly N 1 f < R) :
    unpack R (poly N R f) j = if j<N then f j else 0 := by
  split
  · exact polyExtract h (by assumption)
  rename_i hj
  have hr : 1 ≤ R := by omega
  rw [Kernel.unpackAt,Nat.div_eq_of_lt ((polyDigits N R f h).trans_le (Nat.pow_le_pow_right hr
    (show N ≤ j by omega))),Nat.zero_mod]

theorem positivePart (F : Bool → ℕ → ℕ) (G : ℕ → ℕ)
    (h : PackedTo n (F true)) (eq : ∀ r, F false r = F true r + poly (n+1) r G) (j : ℕ) :
    valueAt F j = if j≤n then G j else 0 := by
  obtain ⟨A,y⟩ := expandPack h
  have both (r : ℕ) : F false r = poly (n+1) r (fun x => A x+G x) := by
    rw [eq,y]
    simp only [poly,add_mul,sum_add_distrib]
  have x1 : poly (n+1) 1 A < size F := by rw [←y];unfold size;omega
  have x2 : poly (n+1) 1 (fun x => A x+G x) < size F := by rw [←both];unfold size;omega
  rw [valueAt,digit,digit,both,y,readPolyAll _ _ _ _ x2,readPolyAll _ _ _ _ x1]
  simp only [Nat.lt_succ_iff];split <;> omega

#print axioms positivePart
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

