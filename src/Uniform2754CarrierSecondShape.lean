import Uniform2754CarrierSecondEntry
import Uniform2754CarrierShapeRow

/-! Only the displacement b-p.a can contribute to a second-roll
target. This lets the row price use the incoming count p.a. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
noncomputable section

def priorPathMass (T : Table) (H k x : ℕ) (p : Census) (r : SecondMenu) (ws : List ℕ) (σ : Shape) :=
  ∑ i ∈ range (r.a+1), ∑ b ∈ range (H+1),
    if p = prior i x b ∧ T p * 2^144 ≤ r.seed H x i b then
      if shapeOf (rawBlock (asRanked r) k i ws) = σ then massOf (rawBlock (asRanked r) k i ws) else 0
    else 0

def priorMass (T : Table) (H k x : ℕ) (p : Census) (rs : List SecondMenu) (σ : Shape) :=
  (rs.map fun r =>
    ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map fun ws => priorPathMass T H k x p r ws σ).sum).sum

variable {n k K : ℕ} {rs : List SecondMenu}

theorem prior_path_price (A : Finset Shape) (p : Census) (T : Table) (H x j y : ℕ)
    (shape : (rs.map asRanked).all (shaped n k K) = true)
    {r : SecondMenu} (hr : r ∈ rs) {ws : List ℕ} (hw : ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) :
    (∑ σ ∈ A, lane false (unitOf σ) p ⟨k,K-k,j,y,0⟩ * priorPathMass T H k x p r ws σ) ≤
      priorLane T H k K x j y p r ws := by
  simp only [priorPathMass,priorLane,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  by_cases use : p = prior i x b ∧ T p * 2^144 ≤ r.seed H x i b
  · simp only [if_pos use]
    rw [use.1]
    exact unit_price false _ _ _ _ (raw_valid shape (r:=asRanked r) (List.mem_map_of_mem hr) hw (Nat.le_of_lt_succ (mem_range.mp hi)))
  · simp [use]

theorem prior_mass_entry (S : Step) (last : S.last = false) (T : Table) (H x j y : ℕ)
    (shape : (rs.map asRanked).all (shaped n k K) = true) (p : Census) (hp : p ∈ S.source)
    (pay : ∀ w ∈ S.menu p, lane false (unitOf (shapeOf w)) p ⟨k,K-k,j,y,0⟩ ≠ 0 →
      menuMass (S.menu p) (shapeOf w) * 2^672 ≤ priorMass T H k x p rs (shapeOf w)) :
    entry S p ⟨k,K-k,j,y,0⟩ * 2^672 ≤ (rs.map fun r => ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (priorLane T H k K x j y p r)).sum).sum := by
  let z : Census := ⟨k,K-k,j,y,0⟩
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
  apply le_trans (b:=∑ σ ∈ A, lane false (unitOf σ) p z * priorMass T H k x p rs σ)
  · refine sum_le_sum fun σ hσ => ?_
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hσ)
    by_cases h : lane false (unitOf (shapeOf w)) p z = 0
    · simp [h]
    have v := S.valid p hp w hw
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pay w hw h) (laneNN false (w:=unitOf (shapeOf w))
      ⟨v.1,v.2.1,v.2.2.1,zero_le_one,zero_le_one⟩ _ _)
  · apply price_list false A p z rs (fun r σ =>
      ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map fun ws => priorPathMass T H k x p r ws σ).sum)
    intro r hr
    exact price_list false A p z _ (priorPathMass T H k x p r) _ fun _ hw => prior_path_price A p T H x j y shape hr hw

theorem prior_displacement (T : Table) (H k K j y : ℕ) (p : Census) (r : SecondMenu) :
    priorMenu T H k K j y p r =
      ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (priorLane T H k K p.a j y p r)).sum := by
  have miss (x : ℕ) (hne : p.a ≠ x) :
      ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map (priorLane T H k K x j y p r)).sum = 0 := by
    have z : priorLane T H k K x j y p r = fun _ => 0 := by
      funext ws
      have ne (i h : ℕ) : p ≠ prior i x h := fun e => hne (congrArg Census.a e)
      simp [priorLane,ne]
    simp [z]
  unfold priorMenu
  by_cases h : p.a ≤ j
  · rw [sum_eq_single_of_mem (j-p.a) (mem_range.mpr (by omega)),Nat.sub_sub_self h]
    intro v hv ne
    exact miss _ (by simp only [mem_range] at hv; omega)
  · rw [sum_eq_zero]
    · symm
      have z : priorLane T H k K p.a j y p r = fun _ => 0 := by
        funext ws
        refine sum_eq_zero fun i _ => sum_eq_zero fun b _ => ?_
        split
        · apply off
          simp only [target,Bool.false_eq_true,if_false,Census.mk.injEq]
          omega
        · rfl
      simp [z]
    · intro v _
      exact miss _ (by omega)

theorem prior_roll (S : Step) (last : S.last = false) (T : Table) (H j y q : ℕ)
    (shape : (rs.map asRanked).all (shaped n k K) = true) (nn : good T)
    (pay : ∀ p ∈ S.source, T p ≠ 0 → ∀ w ∈ S.menu p,
      lane false (unitOf (shapeOf w)) p ⟨k,K-k,j,y,0⟩ ≠ 0 →
      menuMass (S.menu p) (shapeOf w) * 2^672 ≤ priorMass T H k p.a p rs (shapeOf w))
    (paid : SecondMenu.cost H j y rs ≤ q) :
    roll S T ⟨k,K-k,j,y,0⟩ ≤ (q : ℚ) / 2^816 := by
  refine second_roll S T H j y q shape nn ?_ paid
  intro p hp live
  unfold priorPrice
  rw [show priorMenu T H k K j y p = _ from funext (prior_displacement T H k K j y p)]
  exact prior_mass_entry S last T H p.a j y shape p hp (pay p hp live)

#print axioms prior_roll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
