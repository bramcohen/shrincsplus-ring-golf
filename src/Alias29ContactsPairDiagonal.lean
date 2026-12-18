import Alias29ContactsPairBinomial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

variable {H : Type} [Fintype H] [DecidableEq H] (ρ : H → Bool → ℕ)
  {q R U : ℕ} (s : Fintype.card H ≤ q) (v : countPoint ρ 1 1 < R) (z : countPoint ρ 1 1 < U)
include s v z
theorem diagonal {d : ℕ} (h : d≤q) :
    (∑ e ∈ range (d+1), unpack R (code ρ q R) (slotIndex q d e)) =
      unpack U (countPoint ρ U U) d := by
  have u := pointCoeff ρ U 1 1 z d
  simp only [pow_one] at u
  rw [u,atDegree,sum_filter]
  have w : ∀ e ∈ range (d+1), unpack R (code ρ q R) (slotIndex q d e) =
      ∑ p : Pick H, if load p false + load p true=d ∧ load p false=e then ticks ρ p else 0 :=
    fun e m => singleBand ρ s v h (Nat.le_of_lt_succ (mem_range.mp m))
  rw [sum_congr rfl w,sum_comm]
  apply sum_congr rfl
  intro p _
  simp only [addressAt,one_mul]
  by_cases l : load p false + load p true=d
  · have t : load p false∈range (d+1) := mem_range.mpr (by omega)
    simp [l,t]
  simp [l]

theorem lowPoint {d e D : ℕ} (h : d≤q) (a : e≤d) (t : d<D) :
    unpack R (code ρ q R) (slotIndex q d e) =
      unpack U (countPoint ρ (U^(D+1)) (U^D)) (D*d+e) := by
  rw [singleBand ρ s v h a,pointCoeff _ _ _ _ z,atDegree,sum_filter]
  apply sum_congr rfl
  intro p _
  have eq : addressAt (D+1) D p = D*d+e ↔ load p false + load p true=d ∧ load p false=e := by
    unfold addressAt
    have m : (D+1)*load p false + D*load p true =
        D*(load p false + load p true) + load p false := by ring
    rw [m]
    constructor
    · intro y
      rcases lt_trichotomy (load p false+load p true) d with l|l|l
      · have k := Nat.mul_le_mul_left D l
        rw [Nat.mul_succ] at k;omega
      · rw [l] at y;omega
      have k := Nat.mul_le_mul_left D l
      rw [Nat.mul_succ] at k;omega
    rintro ⟨l,r⟩;rw [l,r]
  simp only [eq]
#print axioms diagonal
#print axioms lowPoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
