import Uniform2754CarrierThirdEntry
import Uniform2754CarrierShapeRow

/-! Only the selected early count contributes to the band. Compare
physical shapes against the raw word mass at that count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
noncomputable section
set_option maxHeartbeats 2000000

def pathMass (T : Table) (L k : ℕ) (p : Census) (r : ThirdMenu) (ws : List ℕ) (σ : Shape) :=
  if (indices ws).2.1 = r.menu.input.e then
    ∑ x ∈ range (L+1), ∑ i ∈ range (r.a+1), ∑ b ∈ range (L+1), ∑ c ∈ range (L+1),
      if p = state i x b c ∧ T p * 2^144 ≤ r.incoming L i x b c then
        if shapeOf (block r k i ws) = σ then massOf (block r k i ws) else 0
      else 0
  else 0

def rawMass (T : Table) (L k : ℕ) (p : Census) (rs : List ThirdMenu) (σ : Shape) :=
  (rs.map fun r =>
    ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map fun ws => pathMass T L k p r ws σ).sum).sum

variable {n k a : ℕ} {rs : List ThirdMenu}

theorem path_price (A : Finset Shape) (p z : Census) (T : Table) (L : ℕ)
    (shape : (rs.map ranked).all (shaped n k (k+a)) = true)
    {r : ThirdMenu} (hr : r ∈ rs) {ws : List ℕ} (hw : ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) :
    (∑ σ ∈ A, lane false (unitOf σ) p z * pathMass T L k p r ws σ) ≤
      sourcePath T L k z p r ws := by
  by_cases hit : (indices ws).2.1 = r.menu.input.e
  · simp only [pathMass,sourcePath,hit,if_true,mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    rw [sum_comm]
    refine sum_le_sum fun b _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun c _ => ?_
    by_cases use : p = state i x b c ∧ T p * 2^144 ≤ r.incoming L i x b c
    · simp only [if_pos use]
      rw [use.1]
      exact OnePool.unit_price false _ _ _ _ (block_valid shape hr hw (Nat.le_of_lt_succ (mem_range.mp hi)))
    · simp [use]
  · simp [sourcePath,pathMass,hit]

theorem mass_entry (S : Step) (last : S.last = false) (T : Table) (L : ℕ) (z : Census)
    (shape : (rs.map ranked).all (shaped n k (k+a)) = true) (p : Census) (hp : p ∈ S.source)
    (pay : ∀ w ∈ S.menu p, lane false (unitOf (shapeOf w)) p z ≠ 0 →
      menuMass (S.menu p) (shapeOf w) * 2^672 ≤ rawMass T L k p rs (shapeOf w)) :
    entry S p z * 2^672 ≤ sourcePrice T L k z p rs := by
  let A := ((S.menu p).map shapeOf).toFinset
  have eq : entry S p z =
      ∑ σ ∈ A, lane false (unitOf σ) p z * menuMass (S.menu p) σ := by
    rw [entry,last,menuSplit]
    have hall : (S.menu p).filter (fun w => decide (shapeOf w ∈ A)) = S.menu p := by
      apply List.filter_eq_self.mpr
      intro w hw
      exact decide_eq_true (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩))
    rw [hall]
  rw [eq,sum_mul]
  apply le_trans (b:=∑ σ ∈ A, lane false (unitOf σ) p z * rawMass T L k p rs σ)
  · refine sum_le_sum fun σ hσ => ?_
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hσ)
    by_cases h : lane false (unitOf (shapeOf w)) p z = 0
    · simp [h]
    have v := S.valid p hp w hw
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pay w hw h) (laneNN false (w:=unitOf (shapeOf w))
      ⟨v.1,v.2.1,v.2.2.1,zero_le_one,zero_le_one⟩ _ _)
  · apply OnePool.price_list false A p z rs (fun r σ =>
      ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map fun ws => pathMass T L k p r ws σ).sum)
    intro r hr
    exact OnePool.price_list false A p z _ (pathMass T L k p r) _ fun _ hw => path_price A p z T L shape hr hw

#print axioms mass_entry
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
