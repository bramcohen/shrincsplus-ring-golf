import Mathlib.Tactic

/-! Ordered upper vectors for shared prefixes. See InteriorOrderedPool2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000

def OrderedVec {n : ℕ} (R : Fin n → Fin n → Prop) (v : Fin n → ℚ) :=
  (∀ i, 0 ≤ v i) ∧ ∀ i j, R i j → v i ≤ v j

def ShiftRows {m n : ℕ} (P : Fin m → Fin m → Prop) (R : Fin n → Fin n → Prop)
    (M : Fin m → Fin n → ℕ) :=
  ∀ i j, P i j → ∃ e : Equiv.Perm (Fin n),
    ∀ t, M i t ≤ M j (e t) ∧ (M i t ≠ 0 → R t (e t))

theorem shifted_dot {m n : ℕ} {P : Fin m → Fin m → Prop} {R : Fin n → Fin n → Prop}
    {M : Fin m → Fin n → ℕ} (ok : ShiftRows P R M)
    {v : Fin n → ℚ} (hv : OrderedVec R v) :
    OrderedVec P (fun i => ∑ t, (M i t : ℚ) * v t) := by
  constructor
  · intro i
    exact sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (hv.1 t)
  intro i j hij
  obtain ⟨e,h⟩ := ok i j hij
  rw [← e.sum_comp (fun t => (M j t : ℚ) * v t)]
  refine sum_le_sum fun t _ => ?_
  by_cases hz : M i t = 0
  · rw [hz,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hv.1 _)
  exact mul_le_mul (Nat.cast_le.mpr (h t).1) (hv.2 t _ ((h t).2 hz))
    (hv.1 _) (Nat.cast_nonneg _)

theorem ordered_pool {ι : Type} (s : Finset ι) (sz : ℕ → ℕ) (depth d : ℕ)
    (hd : 0 < d) (M : ∀ b, Fin (sz b) → Fin (sz (b+1)) → ℕ)
    (R : ∀ b, Fin (sz b) → Fin (sz b) → Prop)
    (Y : ι → ∀ b, Fin (sz b) → ℚ)
    (A : ι → ∀ b, Fin (sz b) → ℕ)
    (V : ∀ b, Fin (sz b) → ℕ)
    (ord : ∀ c ∈ s, ∀ b ≤ depth, ∀ i j, R b i j → A c b i ≤ A c b j)
    (shift : ∀ b < depth, ShiftRows (R b) (R (b+1)) (M b))
    (top : ∀ c ∈ s, ∀ i, Y c depth i ≤ A c depth i)
    (step : ∀ c ∈ s, ∀ b < depth, ∀ v, OrderedVec (R (b+1)) v →
      (∀ j, Y c (b+1) j ≤ v j) → ∀ i, (d : ℚ) * Y c b i ≤
      (d : ℚ) * A c b i + ∑ j, (M b i j : ℚ) * v j)
    (last : ∀ i, ∑ c ∈ s, A c depth i ≤ V depth i)
    (row : ∀ b < depth, ∀ i,
      d * (∑ c ∈ s, A c b i) + ∑ j, M b i j * V (b+1) j ≤ d * V b i) :
    ∀ i, ∑ c ∈ s, Y c 0 i ≤ (V 0 i : ℚ) := by
  have pos : (0 : ℚ) < d := by exact_mod_cast hd
  have go (b : ℕ) (hb : b ≤ depth) :
      ∃ Z : ι → Fin (sz b) → ℚ,
        (∀ c ∈ s, OrderedVec (R b) (Z c) ∧ ∀ i, Y c b i ≤ Z c i) ∧
        ∀ i, ∑ c ∈ s, Z c i ≤ (V b i : ℚ) := by
    induction hb using Nat.decreasingInduction with
    | self =>
      refine ⟨fun c i => (A c depth i : ℚ),?_,?_⟩
      · exact fun c hc => ⟨⟨fun _ => Nat.cast_nonneg _,
          fun i j h => Nat.cast_le.mpr (ord c hc depth le_rfl i j h)⟩,top c hc⟩
      intro i
      simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℚ)).mpr (last i)
    | of_succ b h ih =>
      obtain ⟨W,hw,bill⟩ := ih
      let D (c : ι) (i : Fin (sz b)) := ∑ j, (M b i j : ℚ) * W c j
      let Z (c : ι) (i : Fin (sz b)) := (A c b i : ℚ) + D c i / d
      have eq (c : ι) (i : Fin (sz b)) :
          (d : ℚ) * Z c i = (d : ℚ) * A c b i + D c i := by
        unfold Z
        rw [mul_add, mul_div_cancel₀ _ pos.ne']
      refine ⟨Z,?_,?_⟩
      · intro c hc
        obtain ⟨ow,le⟩ := hw c hc
        have od : OrderedVec (R b) (D c) := shifted_dot (shift b h) ow
        refine ⟨⟨fun i => add_nonneg (Nat.cast_nonneg _) (div_nonneg (od.1 i) pos.le),
          fun i j hij => add_le_add (Nat.cast_le.mpr (ord c hc b h.le i j hij))
            (div_le_div_of_nonneg_right (od.2 i j hij) pos.le)⟩,?_⟩
        intro i
        apply le_of_mul_le_mul_left _ pos
        rw [eq]
        exact step c hc b h (W c) ow le i
      intro i
      have hi := (Nat.cast_le (α := ℚ)).mpr (row b h i)
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at hi
      apply le_of_mul_le_mul_left _ pos
      rw [Finset.mul_sum]
      simp only [eq, D, sum_add_distrib]
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine le_trans (add_le_add le_rfl ?_) hi
      refine sum_le_sum fun j _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (bill j) (Nat.cast_nonneg _)
  obtain ⟨Z,hz,bill⟩ := go 0 (Nat.zero_le _)
  exact fun i => (sum_le_sum fun c hc => (hz c hc).2 i).trans (bill i)

#print axioms shifted_dot
#print axioms ordered_pool
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
