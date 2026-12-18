import Uniform2754ChainHistoryCounts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts DeltaReturn Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def envelope (u b t j : ℕ) : Kind → ℚ
  | .center => 1
  | .one | .two => 0
  | .fresh => (spike t j : ℚ)/4096
  | .older => if j=0 then 2/4096 else 1/4096
  | .free => startRate u b

theorem freshOK {u b : ℕ} (hu : Width u) (pos : 0<b) : 1/4096 ≤ startRate u b := by
  rcases hu with rfl|rfl|rfl <;> unfold startRate num den <;> split_ifs <;> first | omega | norm_num

variable {X : Type} {u b : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
  {S : Finset X} {M : ℚ} {g : Status}

-- The peak is chosen once per history, before the alternative routes are summed.
theorem envelopeBound (hu : Width u) (old : History p key w S b M g) :
    ∃ t : Fin 4, ∀ j, rateAt u b j g ≤ envelope u b t j (kind b g) := by
  cases g with
  | centered | pending => exact ⟨0,fun _ => le_rfl⟩
  | released a i rad tag =>
    have n := old.2.2.1
    have hi := old.2.2.2.1
    by_cases h : b-a = blocks i rad + 1
    · refine ⟨⟨peak (b-a) i,peakSmall h hi⟩,fun j => ?_⟩
      simp only [rateAt,kind,fee,ageKind,if_neg (show ¬ b-a ≤ blocks i rad by omega),
        if_neg (show ¬ b-a < blocks i rad by omega),if_neg (show b-a ≠ blocks i rad by omega),
        if_pos h,envelope,le_refl]
    refine ⟨0,fun j => ?_⟩
    have f := freshOK hu (show 0<b by omega)
    simp only [rateAt,kind,fee,ageKind,if_neg h]
    split_ifs <;> first | omega | (simp [envelope, *] <;> first | simpa using f | (split <;> norm_num))

def maxFour (f : ℕ → ℚ) := max (max (f 0) (f 1)) (max (f 2) (f 3))

theorem fourCap (f : ℕ → ℚ) (t : Fin 4) : f t ≤ maxFour f := by
  fin_cases t <;> norm_num [maxFour]

-- Weights can include arbitrary nonnegative charges from the continuation.
theorem summed {R : Type} (A : Finset R) (slot : R → ℕ) (cost : R → ℚ)
    (hc : ∀ r ∈ A, 0 ≤ cost r) (hu : Width u) (old : History p key w S b M g) :
    (∑ r ∈ A, rateAt u b (slot r) g * cost r) ≤
      maxFour (fun t => ∑ r ∈ A, envelope u b t (slot r) (kind b g) * cost r) := by
  obtain ⟨t,h⟩ := envelopeBound hu old
  exact le_trans (sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (h (slot r)) (hc r hr))
    (fourCap (fun t => ∑ r ∈ A, envelope u b t (slot r) (kind b g) * cost r) t)

#print axioms summed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
