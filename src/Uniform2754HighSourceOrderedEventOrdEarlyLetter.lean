import Uniform2754HighSourceOrderedEventOrdEarlyScan
import Uniform2754HighSourceOrderedEventOrdPinForced
import Uniform2754HighSourceOrderedEventPairCount

/-! Three states describe an occupied run after reading a site.
They record vacancy, the first occupied site and a continued run. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain
open _root_.Uniform2754.EarlyReplay.Scan
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

def state (S : Slice) (x : Site) : State :=
  if x ∈ S then if ∃ y ∈ S, sh y = x then 2 else 1 else 0

theorem state_zero (S : Slice) (x : Site) : state S x = 0 ↔ x ∉ S := by
  unfold state
  split_ifs <;> simp_all

theorem next_state (S : Slice) (x : Site) :
    state S (sh x) = if sh x ∈ S then if x ∈ S then 2 else 1 else 0 := by
  have he : (∃ y ∈ S, sh y = sh x) ↔ x ∈ S := by simp [sh_inj.eq_iff]
  simp [state,he]

def letter (β w : ℝ) (forcedHere : Prop) (a c : State) : ℝ :=
  if c = 0 then if a = 1 ∨ forcedHere then 0 else 1
  else if a = 0 then if c = 1 then w else 0
  else if c = 2 then β * w else 0

variable (b : ℕ → ℚ) (r : Pin → ℝ) (A : Finset Pin) (t : ℕ)

def siteCost (y : Site) : ℝ := if (t,y) ∈ A then 1 else r (t,y)

def matrix (y : Site) : _root_.Uniform2754.EarlyReplay.Scan.Matrix :=
  letter (1 + (b t : ℝ)) (siteCost r A t y) ((t,y) ∈ A)

def fee (S : Slice) (x : Site) : ℝ :=
  if x ∈ S ∧ sh x ∈ S then 1 + (b t : ℝ) else 1

def emit (S : Slice) (x : Site) : ℝ :=
  if x ∈ S then siteCost r A t x else 1

variable {b r A t} {R : ℕ → Slice} {S : Slice}

theorem matrix_nn (hb : ∀ i, 0 ≤ b i) (hr : ∀ p, 0 ≤ r p) (x : Site) (a c : State) :
    0 ≤ matrix b r A t x a c := by
  have h : 0 ≤ siteCost r A t x := by
    unfold siteCost
    split <;> [exact zero_le_one; exact hr _]
  have hd : 0 ≤ 1 + (b t : ℝ) := add_nonneg zero_le_one (by exact_mod_cast hb t)
  unfold matrix letter
  split_ifs <;> first | exact le_rfl | exact zero_le_one | exact h | exact mul_nonneg hd h

theorem letter_eq (hs : S ∈ allowed R 36 A t) (x : Site) :
    matrix b r A t (sh x) (state S x) (state S (sh x)) =
      fee b t S x * emit r A t S (sh x) := by
  obtain ⟨_,_,hf,hp⟩ := mem_filter.mp hs
  rw [next_state]
  by_cases hy : sh x ∈ S
  · by_cases hx : x ∈ S
    · have hn := mt (state_zero S x).mp (not_not.mpr hx)
      simp [matrix,letter,hy,hx,hn,fee,emit]
    · simp [matrix,letter,hy,hx,(state_zero S x).mpr hx,fee,emit]
  · have ha : (t,sh x) ∉ A := fun h => hy (hf _ h)
    have hn : state S x ≠ 1 := by
      by_cases hx : x ∈ S
      · have h := (hp x hx).2.resolve_left hy
        simp [state,hx,h]
      simp [state,hx]
    simp [matrix,letter,hy,ha,hn,fee,emit]

theorem charges (S : Slice) :
    (∏ x : Site, fee b t S x * emit r A t S (sh x)) = dayWeight b r A t S := by
  have hj : (∏ x : Site, emit r A t S (sh x)) = ∏ x : Site, emit r A t S x :=
    Fintype.prod_bijective sh (Finite.injective_iff_bijective.mp sh_inj) _ _ (fun _ => rfl)
  rw [prod_mul_distrib,hj,← prod_mul_distrib]
  symm
  refine Eq.trans (b := ∏ x ∈ S, fee b t S x * emit r A t S x) (prod_congr rfl ?_) ?_
  · intro x hx
    by_cases hy : sh x ∈ S <;> simp [fee,emit,siteCost,hx,hy]
  · apply prod_subset (subset_univ _)
    intro x _ hx
    simp [fee,emit,hx]

#print axioms letter_eq
#print axioms charges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
