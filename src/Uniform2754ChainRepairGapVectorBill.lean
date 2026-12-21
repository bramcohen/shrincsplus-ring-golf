import Uniform2754ChainRepairGapVectorScalar
import Uniform2754ChainRepairGapLoadRoute

/-! Short lengths use a scalar primary bound for each secondary cardinality. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Walk Finset AnyCut.Grouped
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section

variable {n j : ℕ} {k : Fin 3} {i : Fin 63} {J : Type} {F : Roster n k j i J}
    {b : ℤ → ℕ → Spot → ℚ} {M : ℕ → ℚ} {A : ℕ → ℚ} {C : ℚ}

structure PrimaryRows (F : Roster n k j i J) (b : ℤ → ℕ → Spot → ℚ)
    (M A : ℕ → ℚ) (C : ℚ) : Prop where
  nonneg : ∀ y r u, 0 ≤ b y r u
  kept : ∀ r ∈ Icc 2 n, ∃ p z c q : ℚ, 0 ≤ p ∧ 0 < z ∧ z ≤ 1 ∧ 0 ≤ c ∧
    (∀ d, r ≤ d → M d ≤ c*p^d) ∧ DailyBound i (rowFee F b r p z) q ∧
    c*p^r*q ≤ z^r*A r
  extra : ∃ p c q : ℚ, 0 ≤ p ∧ 0 ≤ c ∧ (∀ d, M d ≤ c*p^d) ∧
    DailyBound i (fun _ => Grouped.baseFee F.w.depth p) q ∧ c*q ≤ C

theorem PrimaryRows.book (H : PrimaryRows F b M A C) :
    ∃ T, TrailBook n i T := by
  obtain ⟨_,_,_,_,_,_,bill,_⟩ := H.extra
  obtain ⟨T,h,_⟩ := bill.book n
  exact ⟨T,h⟩

theorem PrimaryRows.cost (H : PrimaryRows F b M A C) {T : Finset Layout} (h : TrailBook n i T)
    {R : ℕ} {V : Finset Spot → ℚ} {u : ℚ} (nu : 0 ≤ u)
    (nv : ∀ s ∈ smallSets (geometry F) R, 0 ≤ V s) :
    portfolio F M R T (fun s => b s.1) V u ≤
      (∑ r ∈ Icc 2 n,A r * deposits (geometry F) R V r) + C*u := by
  rw [portfolio]
  apply add_le_add
  · refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ ?_
    · obtain ⟨p,z,c,q,np,hz,uz,nc,cap,bill,le⟩ := H.kept r hr
      apply le_of_mul_le_mul_left _ (pow_pos hz r)
      refine (priceRowDiscount F r h.distinct (fun s _ => H.nonneg s.1) np hz.le uz nc cap).trans ?_
      exact (mul_le_mul_of_nonneg_left (flagRowBound F h r H.nonneg np hz.le bill)
        (mul_nonneg nc (pow_nonneg np _))).trans le
    · exact sum_nonneg fun s hs => nv s (mem_filter.mp hs).1
  · obtain ⟨p,c,q,np,nc,cap,bill,le⟩ := H.extra
    refine mul_le_mul_of_nonneg_right ((firstPriceCap F T cap).trans ?_) nu
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (h.bound bill)) nc) le
    exact sum_le_sum fun s hs => carriedBound (a := geom F s) (h.distinct s hs) np

theorem PrimaryRows.menu {hj : j < 26} {w : WindowPlan j i} {hw : w.depth ≤ 11}
    (H : PrimaryRows (emptyRoster n k hj w hw) b M A C)
    {l R : ℕ} {u q : ℚ} {V : Finset Spot → ℚ}
    (nu : 0 ≤ u) (check : Plan.residualTest n j w R u)
    (wide : 4*(R:ℤ) ≤ w.width*size w.depth)
    (site : ∀ s ∈ smallSets (geometry (emptyRoster n k hj w hw)) R, Plan.localPrice n j l s (V s))
    (nv : ∀ s ∈ smallSets (geometry (emptyRoster n k hj w hw)) R, 0 ≤ V s)
    (bill : (∑ r ∈ Icc 2 n,A r * deposits (geometry (emptyRoster n k hj w hw)) R V r) + C*u ≤ q) :
    Menu n k hj w hw l M q := by
  obtain ⟨T,h⟩ := H.book
  exact .inl ⟨R,u,T,fun s => b s.1,V,nu,check,layouts h.exhaustive j,wide,
    fun s _ => H.nonneg s.1,site,nv,(H.cost h nu nv).trans bill⟩

#print axioms PrimaryRows.cost
#print axioms PrimaryRows.menu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
