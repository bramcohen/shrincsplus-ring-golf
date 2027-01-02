import Uniform2754IncompleteD1MaskStep
import Uniform2754IncompleteD1ScatterPay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.D1.Fresh (Scatter)
set_option Elab.async false

structure MaskLookup (n : ℕ) (routes : ℕ → List Marks) where
  size : ℕ
  index : Marks → ℕ
  selectors : ℕ → Scatter
  count : ℕ
  bits : ℕ
  pos : 0 < bits
  room : Scatter.weightSum count selectors < 2^bits
  checked : Scatter.check bits count selectors (fun j => (routes j).map index) n = true
  inside : ∀ j < n, ∀ m ∈ routes j, index m < size

namespace MaskLookup
variable {n : ℕ} {routes : ℕ → List Marks} (table : MaskLookup n routes)

def applyRow (w x : ℕ) := Scatter.packed w n table.count table.selectors x

theorem payment {w x b : ℕ} (hw : 0 < w) (hb : b ≤ w) (src : _root_.Uniform2754.SideEval.Wide.guard w n b x = true)
    (cap : Scatter.weightSum table.count table.selectors * 2^b < 2^w)
    (cost : Marks → ℚ) (pay : ℕ → ℚ)
    (lookup : ∀ j < n, digit w j x ≠ 0 → ∀ m ∈ routes j, cost m = pay (table.index m)) :
    (∑ j ∈ range n, (digit w j x : ℚ) * ((routes j).map cost).sum) =
      ∑ d ∈ range table.size, (digit w d (table.applyRow w x) : ℚ) * pay d := by
  have lt : ∀ j < n, ∀ i ∈ (routes j).map table.index, i < table.size := by
    intro j hj i hi
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hi
    exact table.inside j hj m hm
  rw [applyRow,←Scatter.scatterPay table.pos table.room table.checked hw hb src cap table.size lt]
  apply sum_congr rfl
  intro j hj
  by_cases z : digit w j x = 0
  · simp [z]
  rw [List.map_map]
  apply congrArg ((digit w j x : ℚ) * ·)
  apply congrArg List.sum
  exact List.map_congr_left (lookup j (mem_range.mp hj) z)

end MaskLookup
end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit guard)
open _root_.Uniform2754.D1.Fresh (Scatter)
set_option Elab.async false

def routedPay (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (h : ℕ) (v : Move) (m : Marks) :=
  ((maskRoutes (t%4) (min s.center 4) h v.check m).map
    (maskPay p r t f (target r t s {} v))).sum

theorem maskBatch (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (h j n : ℕ) (ms : ℕ → Marks) (mass : ℕ → ℕ) (out : Move → ℚ)
    (row : ∀ v ∈ uniformMoves r t s (j+h), v.weight ≠ 0 →
      (∑ i ∈ range n, (mass i : ℚ) * routedPay p r t f s h v (ms i)) = out v) :
    (∑ i ∈ range n, (mass i : ℚ) * maskModes p r t f s (ms i) h j) =
      if t == r.last && j+h != s.center then 0 else
        ((uniformMoves r t s (j+h)).map fun v => (v.weight : ℚ) / 2^v.shift * out v).sum := by
  unfold maskModes
  split
  · simp
  generalize uniformMoves r t s (j+h) = movesList at row ⊢
  induction movesList with
  | nil => simp
  | cons v vs ih =>
    have tail := ih (fun u hu => row u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    rw [tail]
    apply congrArg (· + _)
    by_cases zero : v.weight = 0
    · simp [zero]
    rw [←row v (by simp) zero,mul_sum]
    apply sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _

end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
