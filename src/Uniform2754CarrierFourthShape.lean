import Uniform2754CarrierFourthEntry
import Uniform2754CarrierShapeRow

/-! A fixed census has a unique incoming load slice and survivor
count. Only those paths can pay for a shape of the physical step. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
noncomputable section
set_option maxHeartbeats 2000000

def accepts (k u : ℕ) (lo hi : ℕ → ℕ) (p : Census) (r : FourthMenu) : Prop :=
  p.centers ≤ r.a ∧ p.load-p.centers ≤ k+u-p.centers ∧ lo r.group ≤ Moments.demand p ∧ Moments.demand p ≤ hi r.group

open scoped Classical

theorem unique (k u : ℕ) (lo hi : ℕ → ℕ) (z p : Census) (r : FourthMenu) (ws : List ℕ) :
    sourcePath k u lo hi z p r ws =
      if accepts k u lo hi p r ∧ (indices ws).2.1 = r.menu.input.e then
        lane false (block r k p.centers ws) p z else 0 := by
  by_cases hit : (indices ws).2.1 = r.menu.input.e
  · simp only [sourcePath,hit,if_true,and_true]
    split
    · rename_i fits
      unfold accepts at fits
      have le : p.centers ≤ p.load := by unfold Census.load; omega
      rw [sum_eq_single_of_mem p.centers (mem_range.mpr (by omega)),
        sum_eq_single_of_mem (p.load-p.centers) (mem_range.mpr (by omega))]
      · rw [if_pos ((mem_states _ _ _ _ _).mpr ⟨rfl,by omega,fits.2.2⟩)]
      · intro h _ ne
        rw [if_neg (fun hp => ne (by have he := ((mem_states _ _ _ _ _).mp hp).2.1; omega))]
      · intro i _ ne
        exact sum_eq_zero fun _ _ => if_neg fun hp => ne ((mem_states _ _ _ _ _).mp hp).1.symm
    · rename_i miss
      refine sum_eq_zero fun i hi' => sum_eq_zero fun h hh => ?_
      refine if_neg fun hp => miss ?_
      obtain ⟨hc,hl,hg⟩ := (mem_states _ _ _ _ _).mp hp
      simp only [mem_range] at hi' hh
      exact ⟨by omega,by omega,hg⟩
  · simp [sourcePath,hit]

def pathMass (k u : ℕ) (lo hi : ℕ → ℕ) (p : Census) (r : FourthMenu) (ws : List ℕ) (σ : Shape) :=
  if accepts k u lo hi p r ∧ (indices ws).2.1 = r.menu.input.e then
    if shapeOf (block r k p.centers ws) = σ then massOf (block r k p.centers ws) else 0
  else 0

def rawMass (k u : ℕ) (lo hi : ℕ → ℕ) (p : Census) (rs : List FourthMenu) (σ : Shape) :=
  (rs.map fun r =>
    ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map fun ws => pathMass k u lo hi p r ws σ).sum).sum

variable {n k u a b : ℕ} {rs : List FourthMenu}

theorem path_price (A : Finset Shape) (p z : Census) (lo hi : ℕ → ℕ)
    {r : FourthMenu} (shape : valid n k u a b r = true)
    {ws : List ℕ} (hw : ws ∈ _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) :
    (∑ σ ∈ A, lane false (unitOf σ) p z * pathMass k u lo hi p r ws σ) ≤
      sourcePath k u lo hi z p r ws := by
  rw [unique]
  split
  · rename_i ok
    simp only [pathMass,if_pos ok]
    exact OnePool.unit_price false _ _ _ _ (block_valid shape hw ok.1.1)
  · rename_i miss
    simp [pathMass,miss]

theorem mass_entry (S : Step) (last : S.last = false) (lo hi : ℕ → ℕ) (z : Census)
    (shape : rs.all (valid n k u a b) = true) (p : Census) (hp : p ∈ S.source)
    (pay : ∀ w ∈ S.menu p, lane false (unitOf (shapeOf w)) p z ≠ 0 →
      menuMass (S.menu p) (shapeOf w) * 2^672 ≤ rawMass k u lo hi p rs (shapeOf w)) :
    entry S p z * 2^672 ≤ sourcePrice k u lo hi z p rs := by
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
  apply le_trans (b:=∑ σ ∈ A, lane false (unitOf σ) p z * rawMass k u lo hi p rs σ)
  · refine sum_le_sum fun σ hσ => ?_
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hσ)
    by_cases h : lane false (unitOf (shapeOf w)) p z = 0
    · simp [h]
    have v := S.valid p hp w hw
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pay w hw h) (laneNN false (w:=unitOf (shapeOf w))
      ⟨v.1,v.2.1,v.2.2.1,zero_le_one,zero_le_one⟩ _ _)
  · apply OnePool.price_list false A p z rs (fun r σ =>
      ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map fun ws => pathMass k u lo hi p r ws σ).sum)
    intro r hr
    exact OnePool.price_list false A p z _ (pathMass k u lo hi p r) _ fun _ hw => path_price A p z lo hi (List.all_eq_true.mp shape r hr) hw

#print axioms mass_entry
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
