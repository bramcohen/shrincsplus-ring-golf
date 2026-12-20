import Uniform2754CarrierFourthImage
import Uniform2754CarrierFourthReindex

/-! The load equation fixes the source load for each direct reuse
count. A path with too many marks never reaches the target group. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset Polynomial Moments
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000

def charge (T : Table) (w : Block) (lo hi h t : ℕ) :=
  C (localFee false w t * (t.factorial : ℚ)) *
    (1+X)^(w.marks-w.early) * incoming T w.survivors h lo hi t

theorem select (T : Table) (w : Block) (valid : w.valid) (lo hi u a b M h t : ℕ)
    (size : w.fresh+w.early+M=u) (grp : a ≤ M ∧ M ≤ b) (ht : t ≤ h) :
    C (route w w.survivors h w.k u (fun m => a ≤ m ∧ m ≤ b) t * (t.factorial : ℚ)) *
        (1+X)^(w.marks-w.early) * incoming T w.survivors h lo hi t =
      if w.marks-w.early ≤ M ∧ w.returns ≤ t ∧ t-w.returns ≤ w.departures ∧
        h=M-(w.marks-w.early)+t then charge T w lo hi h t else 0 := by
  unfold route
  have ok : w.survivors ≤ w.opened ∧ w.early ≤ w.marks ∧ w.returns ≤ w.marks :=
    ⟨valid.1,valid.2.1,valid.2.2.1⟩
  unfold Block.opened at ok
  by_cases hit : w.marks-w.early ≤ M ∧ w.returns ≤ t ∧ t-w.returns ≤ w.departures ∧
      h=M-(w.marks-w.early)+t
  · rw [if_pos hit]
    split
    · rfl
    · unfold increase Block.departures Block.opened at *
      omega
  · rw [if_neg hit]
    split
    · unfold increase Block.departures Block.opened at *
      omega
    · simp

def through (T : Table) (w : Block) (lo hi u a b : ℕ) :=
  ∑ h ∈ range (w.k+u-w.survivors+1),
    output (states w.k u a b) (blockImage (states w.survivors h lo hi) T w)

theorem through_eq (T : Table) (w : Block) (valid : w.valid) (lo hi u a b M : ℕ)
    (size : w.fresh+w.early+M=u) (grp : a ≤ M ∧ M ≤ b) :
    through T w lo hi u a b =
      if w.marks-w.early ≤ M then
        ∑ r ∈ range (w.departures+1),
          charge T w lo hi (M-(w.marks-w.early)+(w.returns+r)) (w.returns+r)
      else 0 := by
  unfold through
  simp only [image T w valid]
  split
  · rename_i hit
    have fits : M-(w.marks-w.early)+w.returns+w.departures ≤ w.k+u-w.survivors := by
      unfold Block.valid Block.departures Block.opened at *
      omega
    rw [← _root_.Uniform2754.CarrierFourth.reindex _ _ _ _ fits (charge T w lo hi)]
    refine sum_congr rfl fun h _ => sum_congr rfl fun t ht => ?_
    rw [select T w valid lo hi u a b M h t size grp (Nat.le_of_lt_succ (mem_range.mp ht))]
    simp only [hit,true_and]
  · rename_i miss
    refine sum_eq_zero fun h _ => sum_eq_zero fun t ht => ?_
    rw [select T w valid lo hi u a b M h t size grp (Nat.le_of_lt_succ (mem_range.mp ht)),
      if_neg (fun he => miss he.1)]

#print axioms through_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
