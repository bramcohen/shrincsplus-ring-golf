import Uniform2754CarrierSecondShape
import Uniform2754CarrierQuotedTable

/-! Price a second-roll supply with day-32 seeds. Each active shape
determines the two ranks, and the source fixes the old count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section

def priorApplicable (T : Table) (H k i x b : ℕ) (w : Block) (r : SecondMenu) :=
  i ≤ r.a ∧ b ≤ H ∧ T (prior i x b) * 2^144 ≤ r.seed H x i b ∧
    k = w.k ∧ r.a-k = w.fresh ∧ i = w.survivors

open scoped Classical in
def priorBucket (T : Table) (H k i x b : ℕ) (w : Block) (r : SecondMenu) :=
  if priorApplicable T H k i x b w r then
    (r.weights i : ℚ) * bucket (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) w.marks w.early w.returns
  else 0

theorem prior_path (T : Table) (H k i x b : ℕ) (w : Block) (r : SecondMenu) (ws : List ℕ) :
    priorPathMass T H k x (prior i x b) r ws (shapeOf w) =
      if i ≤ r.a ∧ b ≤ H ∧ T (prior i x b) * 2^144 ≤ r.seed H x i b ∧
         k = w.k ∧ r.a-k = w.fresh ∧ i = w.survivors then
        (r.weights i : ℚ) * (if indices ws = (w.marks,w.early,w.returns)
          then ((ws.map fee).prod : ℚ) else 0)
      else 0 := by
  by_cases fits : i ≤ r.a ∧ b ≤ H
  · rw [priorPathMass,sum_eq_single_of_mem i (mem_range.mpr (by omega)),
      sum_eq_single_of_mem b (mem_range.mpr (by omega))]
    · unfold SecondMenu.a at fits
      simp [fits.1,fits.2,shapeOf,rawBlock,asRanked,Ranked.a,SecondMenu.a,massOf,indices,ite_and,mul_ite]
    · intro y _ hy
      simp [prior,Ne.symm hy]
    · intro x _ hx
      simp [prior,Ne.symm hx]
  · rw [if_neg (by tauto),priorPathMass]
    refine sum_eq_zero fun a hx => sum_eq_zero fun y hy => ?_
    have ne : prior i x b ≠ prior a x y := by
      have := mem_range.mp hx
      have := mem_range.mp hy
      simp only [prior,ne_eq,Census.mk.injEq]
      omega
    simp [ne]

theorem prior_mass (T : Table) (H k i x b : ℕ) (w : Block) (rs : List SecondMenu) :
    priorMass T H k x (prior i x b) rs (shapeOf w) =
      (rs.map (priorBucket T H k i x b w)).sum := by
  unfold priorMass
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [prior_path]
  unfold priorBucket priorApplicable bucket
  induction _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.cast_add]
    split <;> simp_all [mul_add]

/-- On a canonical supply only the listed row masses at live prior
sources and contributing shapes need to be compared. -/
theorem second_supply {n H k K j y q : ℕ} {rs : List SecondMenu}
    (Φ : Supply) (T : Table) (nn : good T)
    (support : ∀ p ∈ Φ.source, T p ≠ 0 → ∃ i x b, p = prior i x b)
    (shape : (rs.map asRanked).all (shaped n k K) = true)
    (pay : ∀ i x b, prior i x b ∈ Φ.source → T (prior i x b) ≠ 0 →
      ∀ row ∈ Φ.rows (prior i x b),
        lane false (unitOf row.1) (prior i x b) ⟨k,K-k,j,y,0⟩ ≠ 0 →
        rowMass (Φ.rows (prior i x b)) row.1 * 2^672 ≤
          (rs.map (priorBucket T H k i x b (unitOf row.1))).sum)
    (paid : SecondMenu.cost H j y rs ≤ q) :
    roll (Φ.step 28) T ⟨k,K-k,j,y,0⟩ ≤ (q : ℚ) / 2^816 := by
  refine prior_roll (Φ.step 28) rfl T H j y q shape nn ?_ paid
  intro p hp live w hw active
  have mem : p ∈ Φ.source := List.mem_toFinset.mp hp
  obtain ⟨i,x,b,rfl⟩ := support p mem live
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hw
  change menuMass ((Φ.rows (prior i x b)).map rowBlock) row.1 * 2^672 ≤
    priorMass T H k x (prior i x b) rs (shapeOf (unitOf row.1))
  rw [rowBlockMass,prior_mass]
  exact pay i x b mem live row hrow active

theorem second_bin {n H k K j y q : ℕ} {rs : List SecondMenu}
    (m : ℕ) (B : Census → Shape → ℚ) (T : Table) (nn : good T)
    (support : ∀ p ∈ censusesUpTo m, T p ≠ 0 → ∃ i x b, p = prior i x b)
    (shape : (rs.map asRanked).all (shaped n k K) = true)
    (pay : ∀ i x b, prior i x b ∈ censusesUpTo m → T (prior i x b) ≠ 0 →
      ∀ σ ∈ shapesUpTo m, 0 < B (prior i x b) σ →
        lane false (unitOf σ) (prior i x b) ⟨k,K-k,j,y,0⟩ ≠ 0 →
        B (prior i x b) σ * 2^672 ≤
          (rs.map (priorBucket T H k i x b (unitOf σ))).sum)
    (paid : SecondMenu.cost H j y rs ≤ q) :
    roll ((binTable m B).step 28) T ⟨k,K-k,j,y,0⟩ ≤ (q : ℚ) / 2^816 := by
  refine second_supply (binTable m B) T nn support shape ?_ paid
  intro i x b mem live row hr hit
  obtain ⟨σ,hσ,rfl⟩ := List.mem_map.mp hr
  dsimp only [binTable]
  rw [single_shape _ _ _ (shapes_distinct m),if_pos hσ]
  by_cases pos : 0 < B (prior i x b) σ
  · rw [max_eq_left pos.le]
    exact pay i x b mem live σ hσ pos hit
  · rw [max_eq_right (le_of_not_gt pos),zero_mul]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    unfold priorBucket
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl

theorem prior_key {i x b k K j y : ℕ} {σ : Shape} (hk : k ≤ K)
    (hit : lane false (unitOf σ) (prior i x b) ⟨k,K-k,j,y,0⟩ ≠ 0) :
    σ.1 = k ∧ rankKey σ = K := by
  by_contra h
  apply hit
  apply off
  simp only [target,unitOf,Census.mk.injEq]
  unfold rankKey at h
  omega

def priorNeeded (H : ℕ) (T : Table) (p : Census) (σ : Shape) :=
  T p ≠ 0 ∧ ∃ j y, rankKey σ+j+y ≤ H ∧
    lane false (unitOf σ) p ⟨σ.1,rankKey σ-σ.1,j,y,0⟩ ≠ 0

abbrev PriorRows := ℕ → ℕ → List SecondMenu

open scoped Classical in
def priorQuoted (H : ℕ) (T : Table) (R : PriorRows) (other : Census → Shape → ℚ)
    (p : Census) (σ : Shape) :=
  if priorNeeded H T p σ then
    ((R (rankKey σ) σ.1).map (priorBucket T H σ.1 p.centers p.a p.b (unitOf σ))).sum / 2^672
  else other p σ

theorem priorQuoted_roll {n H k K j y q : ℕ} (m : ℕ) (T : Table) (R : PriorRows)
    (other : Census → Shape → ℚ) (nn : good T)
    (support : ∀ p ∈ censusesUpTo m, T p ≠ 0 → ∃ i x b, p = prior i x b)
    (hk : k ≤ K) (hj : K+j+y ≤ H)
    (shape : ((R K k).map asRanked).all (shaped n k K) = true)
    (paid : SecondMenu.cost H j y (R K k) ≤ q) :
    roll ((binTable m (priorQuoted H T R other)).step 28) T ⟨k,K-k,j,y,0⟩ ≤
      (q : ℚ) / 2^816 := by
  refine second_bin m _ T nn support shape ?_ paid
  intro i x b _ live σ _ _ hit
  obtain ⟨hs,he⟩ := prior_key hk hit
  have take : priorNeeded H T (prior i x b) σ := by
    refine ⟨live,j,y,by rwa [he],?_⟩
    rw [hs,he]
    exact hit
  rw [priorQuoted,if_pos take,he,hs,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))]
  exact le_rfl

#print axioms priorQuoted_roll
#print axioms second_supply
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
