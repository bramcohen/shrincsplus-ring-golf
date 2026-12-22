import Uniform2754OrderedGapRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


structure Sheet (α : Type) where
  keys : Finset α
  count : α → ℕ
  label : α → Bool × Paired.Window

namespace Sheet
variable {α β : Type} (X : Sheet α) (Y : Sheet β)

def sumAt (F : Prices) :=
  ∑ j ∈ X.keys, Directed.state (X.count j) * F (X.label j).1 (X.label j).2

def active := X.keys.filter fun j => X.count j ≠ 0

structure Fits (f : α → β) : Prop where
  into : ∀ j ∈ X.active, f j ∈ Y.keys
  unique : Set.InjOn f ↑X.active
  same : ∀ j ∈ X.active, X.label j = Y.label (f j)
  bound : ∀ j ∈ X.active, X.count j ≤ Y.count (f j)

theorem transfer {f : α → β} (h : Fits X Y f) (F : Prices) (pos : ∀ i w, 0 ≤ F i w) :
    X.sumAt F ≤ Y.sumAt F := by
  let _ : DecidableEq β := Classical.typeDecidableEq β
  unfold sumAt
  have sub : X.active.image f ⊆ Y.keys := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact h.into j hj
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ =>
    mul_nonneg (by unfold Directed.state; positivity) (pos _ _)))
  rw [sum_image h.unique]
  have e : X.active ⊆ X.keys := filter_subset _ _
  rw [←sum_subset e (fun j hj hn => by
    have z : X.count j = 0 := by
      by_contra c
      exact hn (mem_filter.mpr ⟨hj,c⟩)
    simp [z,Directed.state])]
  refine sum_le_sum fun j hj => ?_
  rw [h.same j hj]
  apply mul_le_mul_of_nonneg_right _ (pos _ _)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (h.bound j hj)) (by positivity)
end Sheet

variable {α : Type} (S : Finset α) (B : α → Team)

abbrev Position (α : Type) (β : Type) := Σ _ : α, Σ _ : β, ℕ

def selectBand (b : Team) (r : Bool) := if r then b.right else b.left

def teamSheet : Sheet (Position α Bool) where
  keys := S.sigma (fun j => cells univ (fun r => (selectBand (B j) r).size))
  count j := stateDigit (selectBand (B j.1) j.2.1).packed j.2.2
  label j := ((B j.1).seen,(selectBand (B j.1) j.2.1).atZ (B j.1).row j.2.2)

theorem team_sum (F : Prices) (D : ℕ → ℚ) :
    (teamSheet S B).sumAt F = ∑ j ∈ S, (B j).input F D := by
  simp only [Sheet.sumAt,teamSheet,cells,sum_sigma,Fintype.sum_bool,selectBand,
    Team.input,Band.input,incoming]
  simp [add_comm]

variable (T : Finset Paired.Window) (t : Paired.Window → ℕ → ℕ)

def landed : Sheet (Position Paired.Window Port) where
  keys := T.sigma (fun q => cells (univ : Finset Port) (fun _ => q.x+1))
  count j := t j.1 (slot j.2.1 j.2.2)
  label j := (j.2.1.1,arrive j.1 j.2.2 j.2.1.2)

theorem landed_sum (F : Prices) :
    (landed T t).sumAt F = ∑ q ∈ T, arrival q (t q) F := by
  simp only [Sheet.sumAt,landed,cells,sum_sigma,arrival]

#print axioms Sheet.transfer
#print axioms team_sum
#print axioms landed_sum

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
