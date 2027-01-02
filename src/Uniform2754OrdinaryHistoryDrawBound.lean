import Uniform2754OrdinaryHistoryDrawGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

section
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

/-- Keep the exact selected population, even when it is not a product. -/
def inside (p : X → Path) (Z : H → Finset X) (P : Finset (H → X)) (w : Path)
    (o : Bids H) := P ∩ Fintype.piFinset (pairBox p Z w o)

theorem fixedRow (sub : P ⊆ Fintype.piFinset Z)
    (A B : Finset (Plan H × ℚ)) :
    (∑ a ∈ P,(∑ i ∈ A,if kept (p ∘ a) w 28 i.1 then i.2 else 0) *
      ((∑ e ∈ B,if kept (p ∘ a) w 32 e.1 then e.2 else 0)*finalValue w (p ∘ a))) =
    ∑ i ∈ A, ∑ e ∈ B, (i.2 * e.2) *
      ∑ a ∈ inside p Z P w (i.1,e.1),finalValue w (p ∘ a) := by
  let F := fun a : H → X => finalValue w (p ∘ a)
  let C := fun i e : Plan H × ℚ => inside p Z P w (i.1,e.1)
  have eq (i e) : (∑ a ∈ C i e,F a) =
      ∑ a ∈ P, if a ∈ C i e then F a else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show C i e ⊆ P from inter_subset_left)]
  change _ = ∑ i ∈ A,∑ e ∈ B,(i.2 * e.2) * ∑ a ∈ C i e,F a
  conv_rhs => simp only [eq,mul_sum]
  have swap (i : Plan H × ℚ) :
      (∑ e ∈ B,∑ a ∈ P,(i.2 * e.2) * (if a ∈ C i e then F a else 0)) =
      ∑ a ∈ P,∑ e ∈ B,(i.2 * e.2) * (if a ∈ C i e then F a else 0) := sum_comm
  conv_rhs => simp only [swap]
  conv_rhs => rw [sum_comm]
  simp_rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro e _
  have mem : a ∈ C i e ↔ kept (p ∘ a) w 28 i.1 ∧ kept (p ∘ a) w 32 e.1 := by
    constructor
    · intro h
      have h' := Fintype.mem_piFinset.mp (mem_inter.mp h).2
      exact ⟨fun j => (mem_filter.mp (h' j)).2.1,fun j => (mem_filter.mp (h' j)).2.2⟩
    rintro ⟨h,l⟩
    exact mem_inter.mpr ⟨ha,Fintype.mem_piFinset.mpr fun j =>
      mem_filter.mpr ⟨Fintype.mem_piFinset.mp (sub ha) j,h j,l j⟩⟩
  unfold F
  simp only [mem]
  by_cases a7 : kept (p ∘ a) w 28 i.1 <;> by_cases a8 : kept (p ∘ a) w 32 e.1 <;>
    simp [a7,a8,mul_assoc]

theorem avgPairs (sub : P ⊆ Fintype.piFinset Z) (A : Finset (Plan H × ℚ))
    (B : Row H 8 → Finset (Plan H × ℚ)) :
    (∑ a ∈ P,(∑ i ∈ A,if kept (p ∘ a) w 28 i.1 then i.2 else 0) *
      avg (fun x : Row H 8 =>
        (∑ e ∈ B x,if kept (p ∘ a) w 32 e.1 then e.2 else 0)*finalValue w (p ∘ a))) =
    avg (fun x : Row H 8 => ∑ i ∈ A, ∑ e ∈ B x, (i.2 * e.2) *
      ∑ a ∈ inside p Z P w (i.1,e.1),finalValue w (p ∘ a)) := by
  simp_rw [←avgTimes]
  unfold avg
  rw [←sum_div,sum_comm]
  apply congrArg (fun y : ℚ => y / (Fintype.card (Row H 8):ℚ))
  apply sum_congr rfl
  intro x _
  exact fixedRow (p:=p) (w:=w) sub A (B x)

def terminal (rules : Draws.Rules) (fuel q z : ℕ) (d : Fin 4) (m : Paired.Mask)
    (r : H → Choice) (b : H → Run) (V : Finset H) (Y : ∀ x : Row H 8,Menu q z b x)
    (p : X → Path) (Z : H → Finset X) (w : Path) (P : Finset (H → X)) :=
  avg fun x : Row H 8 =>
    ∑ i ∈ (remaining rules fuel q z d m r b V).choices, ∑ e ∈ (Y x).choices, (i.2 * e.2) *
      ∑ a ∈ inside p Z P w (i.1,e.1),finalValue w (p ∘ a)

theorem terminalEq (rules : Draws.Rules) (fuel : ℕ) (sub : P ⊆ Fintype.piFinset Z)
    (V : Finset H) (Y : ∀ x : Row H 8,Menu q z b x) :
    (∑ a ∈ P,laterMass rules fuel q z d m r b (p ∘ a) w V * nextBill (p ∘ a) w Y) =
      terminal rules fuel q z d m r b V Y p Z w P := by
  refine Eq.trans ?_ (avgPairs (p:=p) (w:=w) sub (remaining rules fuel q z d m r b V).choices
    (fun x => (Y x).choices))
  apply sum_congr rfl
  intro a _
  apply congrArg (fun y : ℚ => y * nextBill (p ∘ a) w Y)
  apply sum_congr rfl
  intro e _
  by_cases h : kept (p ∘ a) w 28 e.1
  · rw [if_pos h]
    exact if_pos h
  rw [if_neg h]
  exact if_neg h
end

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

def charge (rules : Draws.Rules) (fuel q z : ℕ) (d : Fin 4) (m : Paired.Mask)
    (r : H → Choice) (b : H → Run) (V : Finset H) (Y : ∀ x : Row H 8,Menu q z b x)
    (W : Bids H → H → Bool → ℚ) (g : Bids H → H → Status) (T : ℕ → ℕ → ℚ) :=
  avg fun x : Row H 8 =>
    ∑ i ∈ (remaining rules fuel q z d m r b V).choices, ∑ e ∈ (Y x).choices, (i.2 * e.2) *
      amount (W (i.1,e.1)) (g (i.1,e.1)) T

theorem terminalBound (rules : Draws.Rules) (fuel : ℕ) (sub : P ⊆ Fintype.piFinset Z)
    (V : Finset H) (Y : ∀ x : Row H 8,Menu q z b x)
    (W : Bids H → H → Bool → ℚ) (g : Bids H → H → Status) (N : H → ℚ)
    (T : ℕ → ℕ → ℚ) (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    (ok : ∀ (x : Row H 8),∀ i ∈ (remaining rules fuel q z d m r b V).choices,
      ∀ e ∈ (Y x).choices,∀ j,Input p w (pairBox p Z w (i.1,e.1) j) (g (i.1,e.1) j)
        (fun y => N j * W (i.1,e.1) j y)) :
    (∑ a ∈ P,laterMass rules fuel q z d m r b (p ∘ a) w V * nextBill (p ∘ a) w Y) ≤
      (∏ j,N j)*charge rules fuel q z d m r b V Y W g T := by
  rw [terminalEq rules fuel sub]
  unfold terminal charge
  rw [←avgTimes]
  apply avgMono
  intro x
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    ((remaining rules fuel q z d m r b V).low _ hi) ((Y x).low _ he))
  rw [←amountScale]
  refine le_trans ?_ (finalCost (ok x i hi e he) T cap)
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => finalNN ..)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
