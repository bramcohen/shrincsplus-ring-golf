import Uniform2754ChainRimLoss
import Uniform2754FinalBalance21
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

/-- At a given word, only one of the two duty bands can open. -/
def dueAt (b : Fin 11) : Band := if b.val = 7 then 3 else 4

def restricted (j : Band) (E : LossDeck) : LossDeck :=
  fun i n d b => if dueAt b = j then E i n d b else fun _ => 0

def Due (choose : Guide) (E : LossDeck) :=
  ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d, ∀ b : Fin 11, b.val ≤ 7 →
    ∀ g : Fin n → Status, Well b.val g →
    firstLoss (Event.width i) 26 d (netComputed choose i n d) (dueAt b) b g ≤
      E i n d b (detail b.val g)

theorem noDemand {H : Type} [Fintype H] [DecidableEq H] (u k : ℕ) (d : Fin 4)
    (C : RowCost H) (j : Band) (b : Fin 11) (g : H → Status) (h : dueAt b ≠ j) :
    firstLoss u k d C j b g = 0 := by
  by_cases hb : b.val = 7
  · have hn : j ≠ 3 := by simpa [dueAt,hb] using Ne.symm h
    simp [firstLoss,hb,hn,avgConst]
  have hn : j ≠ 4 := by simpa [dueAt,hb] using Ne.symm h
  simp [firstLoss,hb,breach,hn,avgConst]

theorem splitLoss {choose : Guide} {E : LossDeck} (p : Due choose E)
    (j : Band) (i : Fin 3) (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 28) (d : Fin 4) :
    LossChecks (Event.width i) 26 d (netComputed choose i n d) j (restricted j E i n d) := by
  intro b hb g hg
  unfold restricted
  by_cases h : dueAt b = j
  · subst j
    rw [if_pos rfl]
    exact p i n lo hi d b hb g hg
  rw [if_neg h,noDemand _ _ _ _ _ _ _ h]

def amount (Y : Band → Tables) (E : LossDeck) (j : Band) : ℚ :=
  tableCost (if j.val < 3 then directEstimate j (Y j) else lossRate (restricted j E)) * 10^6

def retainedPrice (Y : Band → Tables) (E : LossDeck) : ℚ :=
  (∑ j, amount Y E j) + 123/1000

def Direct (choose : Guide) (Y : Band → Tables) :=
  ∀ j : Band,j.val < 3 → ∀ i n,3 ≤ n → n ≤ 28 → ∀ d,GuideCheck choose i n d j (Y j i n d)

theorem retained {choose : Guide} {Y : Band → Tables} {E : LossDeck}
    (plain : Direct choose Y) (due : Due choose E) :
    (∑ i : Fin 26, retainedAt i) ≤ retainedPrice Y E := by
  have bound : tableCost actualFour ≤ retainedPrice Y E / 10^6 := by
    refine fourPrices choose Y (amount Y E) plain ?_ ?_
    · intro j hj
      rw [amount,if_pos hj,mul_div_cancel_right₀ _ (by norm_num)]
    intro j hj
    rw [amount,if_neg (not_lt.mpr hj),mul_div_cancel_right₀ _ (by norm_num)]
    exact lossBill _ hj _ (splitLoss due j)
  rw [retained_exact] at bound
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℚ) < 10^6)).mp bound

/-- Direct consumer for the signed pooled S9 price condition. -/
theorem signed {choose : Guide} {Y : Band → Tables} {E : LossDeck}
    (plain : Direct choose Y) (due : Due choose E) {d1 : ℚ}
    (pay : d1 + retainedPrice Y E + (∑ j ∈ outsideFour, outsideDelta j) ≤ 40002297285/10^7) :
    d1 + (∑ i : Fin 26, retainedAt i) + (∑ j ∈ outsideFour, outsideDelta j) ≤ 40002297285/10^7 :=
  (add_le_add_left (add_le_add_right (retained plain due) d1) _).trans pay

#print axioms signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
