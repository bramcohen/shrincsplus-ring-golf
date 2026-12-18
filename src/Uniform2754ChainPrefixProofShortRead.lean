import Uniform2754ChainPrefixProofShortGather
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
theorem expandPack {F : ℕ → ℕ} (h : PackedTo n F) :
    ∃ a, ∀ x, F x = poly (n+1) x a := by
  obtain ⟨S,I,w,d,g,u⟩ := h
  refine ⟨atDegree w d,fun x => ?_⟩
  have all : ∀ s ∈ univ, d s ∈ range (n+1) :=
    fun s _ => mem_range.mpr (Nat.lt_succ_of_le (g s))
  rw [u,pack,←sum_fiberwise_of_maps_to all,poly]
  apply sum_congr rfl
  intro j _
  rw [atDegree,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem packLimit {F : ℕ → ℕ} (h : PackedTo n F) (lo : F 1<R) :
    F R < R^(n+1) := by
  obtain ⟨a,e⟩ := expandPack h
  rw [e] at lo ⊢
  exact polyDigits _ _ _ lo

theorem rebase {F : ℕ → ℕ} (h : PackedTo n F) (lo : F 1<R) (hi : F 1<T)
    (j : ℕ) (hj : j ≤ n) :
    unpack R (F R) j = unpack T (F T) j := by
  obtain ⟨S,I,w,d,g,u⟩ := h
  have all : ∀ i, d i < n+1 := fun i => Nat.lt_succ_of_le (g i)
  simp only [u,pack,one_pow,mul_one] at lo hi
  rw [u,u,recover R w d _ all lo j (by omega),recover T w d _ all hi j (by omega)]

#print axioms rebase
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

