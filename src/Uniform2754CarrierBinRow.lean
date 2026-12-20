import Uniform2754CarrierBucketMass
import Uniform2754HighLoadCarrierSupply
import Mathlib.Data.List.Nodup

/-! A bin table lists each shape at most once. Its positive entries
can be compared directly to the paid rank and bucket products. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section

theorem shapes_distinct (m : ℕ) : (shapesUpTo m).Nodup := by
  let l := List.range (m+1)
  have h : l.Nodup := List.nodup_range
  have all : (l.product (l.product (l.product (l.product (l.product l))))).Nodup :=
    h.product (h.product (h.product (h.product (h.product h))))
  unfold shapesUpTo
  apply List.Nodup.filter
  simpa only [l,List.product,List.map_flatMap,List.map_map,Function.comp_def] using all

theorem single_shape (xs : List Shape) (B : Shape → ℚ) (σ : Shape) (h : xs.Nodup) :
    rowMass (xs.map fun τ => (τ,B τ)) σ = if σ ∈ xs then B σ else 0 := by
  induction xs with
  | nil => simp [rowMass]
  | cons τ xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons,rowMass,ih nd]
    by_cases eq : τ = σ
    · subst τ
      simp [ne]
    · simp [eq,Ne.symm eq]

theorem bin_row {n H k K j q : ℕ} {rs : List Ranked}
    (m : ℕ) (B : Census → Shape → ℚ) (T : Table) (nn : good T)
    (support : ∀ p ∈ censusesUpTo m, T p ≠ 0 → ∃ i b, p = terminal i b)
    (shape : rs.all (shaped n k K) = true)
    (pay : ∀ i b, terminal i b ∈ censusesUpTo m → T (terminal i b) ≠ 0 →
      ∀ σ ∈ shapesUpTo m, 0 < B (terminal i b) σ →
        lane true (unitOf σ) (terminal i b) ⟨k,K-k,j,0,0⟩ ≠ 0 →
        B (terminal i b) σ * 2^672 ≤
          (rs.map (bucketMass T H k i b (unitOf σ))).sum)
    (paid : Ranked.amount H j rs ≤ ((H.factorial * 256^H * q : ℕ) : ℚ)) :
    roll ((binTable m B).step 32) T ⟨k,K-k,j,0,0⟩ ≤ (q : ℚ) / 2^768 := by
  refine supply_cap (binTable m B) T nn support shape ?_ paid
  intro i b mem live row hr hit
  obtain ⟨σ,hσ,rfl⟩ := List.mem_map.mp hr
  dsimp only [binTable]
  rw [single_shape _ _ _ (shapes_distinct m),if_pos hσ]
  by_cases pos : 0 < B (terminal i b) σ
  · rw [max_eq_left pos.le]
    exact pay i b mem live σ hσ pos hit
  · rw [max_eq_right (le_of_not_gt pos),zero_mul]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    unfold bucketMass
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl

#print axioms bin_row
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
