import Uniform2754CarrierShiftBill
import Uniform2754CarrierFourthOutput

/-! A shared upper price suffices on every feasible shift. The
individual physical menus can vary inside the source group. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.ShiftFiber
open Finset _root_.Uniform2754.CarrierPacked
noncomputable section
set_option maxHeartbeats 2000000

theorem factor_le (S : Step) (A Z : Finset Census) (T : Table) (i q N : ℕ)
    (slice : ∀ z, z ∈ Z ↔ z.load=i+q)
    (mem : ∀ p ∈ A, p ∈ S.source)
    (shape : ∀ p ∈ A, p.centers=i ∧ p.load ≤ i+q ∧ p.b+p.c+p.d ≤ N)
    (price : ℕ → ℕ → ℚ)
    (nn : good T)
    (pay : ∀ p ∈ A, T p ≠ 0 → ∀ t ≤ p.b+p.c+p.d, ∀ d, p.load+d=i+q →
      menuPrice S.last (S.menu p) p.centers t d ≤ price t d) :
    bill S A Z T ≤
      ∑ t ∈ range (N+1), ∑ h ∈ range (q+1), mass A T i t h * price t (q-h) := by
  simp only [mass,sum_mul,ite_mul,zero_mul]
  conv_rhs =>
    enter [2,t]
    rw [sum_comm]
  rw [sum_comm (s := range (N+1))]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hc,hl,hn⟩ := shape p hp
  have low : i ≤ p.load := by unfold Census.load; omega
  have hm : p.load-i ∈ range (q+1) := by rw [mem_range]; omega
  have hz : ∀ z, z ∈ Z ↔ z.load=p.load+(q-(p.load-i)) := by
    intro z
    rw [slice,show p.load+(q-(p.load-i))=i+q by omega]
  unfold entry
  rw [shift_menu S.last (S.menu p) (S.valid p (mem p hp)) p _ Z hz]
  apply le_trans (b:=T p * ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
    reuse p.b p.c p.d j l * price (j+l) (q-(p.load-i)))
  · by_cases live : T p = 0
    · simp [live]
    apply mul_le_mul_of_nonneg_left _ (nn p)
    refine sum_le_sum fun j hj => sum_le_sum fun l hl' => ?_
    apply mul_le_mul_of_nonneg_left _ (positive _ _ _ _ _)
    simp only [mem_range] at hj hl'
    exact pay p hp live _ (by omega) _ (by omega)
  apply le_of_eq
  rw [← collect p N hn (fun t => price t (q-(p.load-i))),mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single_of_mem _ hm,if_pos (by omega),mul_assoc]
  intro h _ ne
  rw [if_neg (by omega)]

theorem mass_interval (A : Finset Census) (T : Table) (nn : good T) (i t h lo hi : ℕ)
    (shape : ∀ p ∈ A, p.centers=i ∧ lo ≤ Moments.demand p ∧ Moments.demand p ≤ hi) :
    0 ≤ mass A T i t h ∧ mass A T i t h ≤
      (t.factorial : ℚ) * (Fourth.output (Fourth.states i h lo hi) T).coeff t := by
  have pos (p : Census) : 0 ≤ T p * (Moments.two p 0).coeff t :=
    mul_nonneg (nn p) (Fourth.two_nonneg p t)
  rw [Moments.mass_eq,Fourth.output_coeff]
  have eq : (Moments.momentRow A T i h).coeff t =
      ∑ p ∈ A.filter (fun p => p.load=i+h), T p * (Moments.two p 0).coeff t := by
    rw [Moments.momentRow,Polynomial.finsetSum_coeff,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · rw [Polynomial.coeff_C_mul]
    · rw [Polynomial.coeff_zero]
  rw [eq]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun p _ => pos p),
    mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    exact (Fourth.mem_states _ _ _ _ _).mpr ⟨(shape p hm).1,hl,(shape p hm).2⟩
  · exact fun p _ _ => pos p

#print axioms factor_le
#print axioms mass_interval
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.ShiftFiber
