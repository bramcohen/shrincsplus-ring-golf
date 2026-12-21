import Uniform2754CarrierEntryRow
import Uniform2754HighLoadCarrierAccept

/-! Compare the two menus at each six-field shape. Only shapes with
a nonzero unit lane into the specified target need to be paid. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
noncomputable section

def pathMass (T : Table) (H k : ℕ) (p : Census) (r : Ranked) (ws : List ℕ) (σ : Shape) :=
  ∑ i ∈ range (r.a+1), ∑ b ∈ range (H+1),
    if p = terminal i b ∧ T p * 2^96 ≤ unscale H (r.seeds i) b then
      if shapeOf (rawBlock r k i ws) = σ then massOf (rawBlock r k i ws) else 0
    else 0

def rawMass (T : Table) (H k : ℕ) (p : Census) (rs : List Ranked) (σ : Shape) :=
  (rs.map fun r =>
    ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map fun ws => pathMass T H k p r ws σ).sum).sum

theorem unit_price (e : Bool) (A : Finset Shape) (p z : Census) (w : Block) (valid : w.valid) :
    (∑ σ ∈ A, lane e (unitOf σ) p z * (if shapeOf w = σ then massOf w else 0)) ≤
      lane e w p z := by
  simp only [mul_ite,mul_zero,sum_ite_eq]
  split
  · rw [laneScale e w,mul_comm]
  · exact laneNN e valid p z

variable {n k K : ℕ} {rs : List Ranked}

theorem path_price (A : Finset Shape) (p : Census) (T : Table) (H j : ℕ)
    (shape : rs.all (shaped n k K) = true)
    {r : Ranked} (hr : r ∈ rs) {ws : List ℕ} (hw : ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) :
    (∑ σ ∈ A, lane true (unitOf σ) p ⟨k,K-k,j,0,0⟩ * pathMass T H k p r ws σ) ≤
      sourceLane T H k K j p r ws := by
  simp only [pathMass,sourceLane,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  by_cases use : p = terminal i b ∧ T p * 2^96 ≤ unscale H (r.seeds i) b
  · simp only [if_pos use]
    rw [use.1]
    exact unit_price true _ _ _ _ (raw_valid shape hr hw (Nat.le_of_lt_succ (mem_range.mp hi)))
  · simp [use]

theorem price_list (e : Bool) {α : Type} (A : Finset Shape) (p z : Census) (xs : List α)
    (f : α → Shape → ℚ) (g : α → ℚ)
    (h : ∀ x ∈ xs, (∑ σ ∈ A, lane e (unitOf σ) p z * f x σ) ≤ g x) :
    (∑ σ ∈ A, lane e (unitOf σ) p z * (xs.map fun x => f x σ).sum) ≤
      (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem mass_entry (S : Step) (last : S.last = true) (T : Table) (H j : ℕ)
    (shape : rs.all (shaped n k K) = true) (p : Census) (hp : p ∈ S.source)
    (pay : ∀ w ∈ S.menu p, lane true (unitOf (shapeOf w)) p ⟨k,K-k,j,0,0⟩ ≠ 0 →
      menuMass (S.menu p) (shapeOf w) * 2^672 ≤ rawMass T H k p rs (shapeOf w)) :
    entry S p ⟨k,K-k,j,0,0⟩ * 2^672 ≤ sourcePrice T H k K j p rs := by
  let z : Census := ⟨k,K-k,j,0,0⟩
  let A := ((S.menu p).map shapeOf).toFinset
  have eq : entry S p z =
      ∑ σ ∈ A, lane true (unitOf σ) p z * menuMass (S.menu p) σ := by
    rw [entry,last,menuSplit]
    have hall : (S.menu p).filter (fun w => decide (shapeOf w ∈ A)) = S.menu p := by
      apply List.filter_eq_self.mpr
      intro w hw
      exact decide_eq_true (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩))
    rw [hall]
  rw [eq,sum_mul]
  apply le_trans (b:=∑ σ ∈ A, lane true (unitOf σ) p z * rawMass T H k p rs σ)
  · refine sum_le_sum fun σ hσ => ?_
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hσ)
    by_cases h : lane true (unitOf (shapeOf w)) p z = 0
    · simp [h]
    have v := S.valid p hp w hw
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pay w hw h) (laneNN true (w:=unitOf (shapeOf w))
      ⟨v.1,v.2.1,v.2.2.1,zero_le_one,zero_le_one⟩ _ _)
  · apply price_list true A p z rs (fun r σ =>
      ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map fun ws => pathMass T H k p r ws σ).sum)
    intro r hr
    exact price_list true A p z _ (pathMass T H k p r) _ fun _ hw => path_price A p T H j shape hr hw

theorem roll_of_mass (S : Step) (last : S.last = true) (T : Table) (H j q : ℕ)
    (shape : rs.all (shaped n k K) = true) (nn : good T)
    (pay : ∀ p ∈ S.source, T p ≠ 0 → ∀ w ∈ S.menu p,
      lane true (unitOf (shapeOf w)) p ⟨k,K-k,j,0,0⟩ ≠ 0 →
      menuMass (S.menu p) (shapeOf w) * 2^672 ≤ rawMass T H k p rs (shapeOf w))
    (paid : Ranked.amount H j rs ≤ ((H.factorial * 256^H * q : ℕ) : ℚ)) :
    roll S T ⟨k,K-k,j,0,0⟩ ≤ (q : ℚ) / 2^768 :=
  roll_cap S T H j q shape nn (fun p hp h => mass_entry S last T H j shape p hp (pay p hp h)) paid

#print axioms roll_of_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.OnePool
