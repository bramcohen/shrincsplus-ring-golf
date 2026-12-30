import Uniform2752InteriorParamPayment
import Uniform2752InteriorBandShape

/-! Least guard vector, including the compressed counts. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Uniform2752InteriorBandShape
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem double_ceil (x : ℚ) (m : ℕ) (hm : 0 < m) :
    ⌈(⌈x⌉₊ : ℚ) / m⌉₊ = ⌈x / m⌉₊ := by
  have pos : (0 : ℚ) < m := by exact_mod_cast hm
  have iffBound (n : ℕ) : ⌈(⌈x⌉₊ : ℚ) / m⌉₊ ≤ n ↔ ⌈x / m⌉₊ ≤ n := by
    rw [Nat.ceil_le,Nat.ceil_le,div_le_iff₀ pos,div_le_iff₀ pos,← Nat.cast_mul,
      Nat.cast_le,Nat.ceil_le]
  exact le_antisymm ((iffBound _).mpr le_rfl) ((iffBound _).mp le_rfl)

def rounded (R : ℕ → ℚ) (c : ℕ) := ⌈R c * 2^200 / scale 11 c⌉₊

def cell (R : ℕ → ℚ) (i : ℕ) :=
  ((range 13).filter fun c => index 11 c = i).sup (rounded R)

def compressed (R : ℕ → ℚ) : Vec :=
  [(cell R 0,0),(cell R 1,0),(cell R 2,0),(cell R 3,0),(cell R 4,0)]

theorem read_cell (R : ℕ → ℚ) (i : ℕ) (hi : i < 5) :
    qat (qvec (compressed R)) i = ((cell R i : ℚ),0) := by
  rw [qat_qvec]
  have cases5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases5 with rfl|rfl|rfl|rfl|rfl <;> simp [compressed,List.getD]

theorem compressed_valid (R : ℕ → ℚ) : Terminal (compressed R) R := by
  have len : width 11 ≤ (compressed R).length := by
    rw [(sizes.2.2 11 (by decide))]
    rfl
  have ix (c : ℕ) : index 11 c < 5 := by
    unfold index
    rw [centers_eleven]
    omega
  refine ⟨len,?_,fun c _ => by rw [read_cell R _ (ix c)]⟩
  intro c hc
  have le : rounded R c ≤ cell R (index 11 c) :=
    le_sup (f := rounded R) (mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩)
  rw [read_cell R _ (ix c)]
  change R c * 2^200 ≤ scale 11 c * (cell R (index 11 c) : ℚ)
  rw [mul_comm (scale 11 c)]
  exact (div_le_iff₀ (show 0 < scale 11 c by unfold scale; positivity)).mp
    (Nat.ceil_le.mp le)

theorem compressed_least {R : ℕ → ℚ} {v : Vec} (h : Terminal v R) (i : ℕ) :
    cell R i ≤ (v.getD i (0,0)).1 := by
  refine Finset.sup_le fun c hc => ?_
  obtain ⟨mem,rfl⟩ := mem_filter.mp hc
  have bound := h.full c (by have := mem_range.mp mem; omega)
  rw [qat_qvec,mul_comm (scale 11 c)] at bound
  exact Nat.ceil_le.mpr ((div_le_iff₀ (show 0 < scale 11 c by unfold scale; positivity)).mpr bound)

theorem strict_terminal (g : ℕ → ℚ) (f : ℕ) :
    Terminal (compressed (guardRate g f)) (guardRate g f) :=
  compressed_valid _

#print axioms double_ceil
#print axioms read_cell
#print axioms compressed_valid
#print axioms compressed_least
#print axioms strict_terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
