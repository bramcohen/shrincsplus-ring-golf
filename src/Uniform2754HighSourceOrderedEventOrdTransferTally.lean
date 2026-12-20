import Uniform2754HighSourceOrderedEventOrdTransferGeometric

/-! Enumerate the three nonempty choices independently for each
labelled hidden copy. The count at fixed totals is forkWays. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

abbrev Totals := ℕ × ℕ

def sendLeft (p : Totals) : Totals := (p.1+1,p.2)
def sendRight (p : Totals) : Totals := (p.1,p.2+1)
def sendBoth (p : Totals) : Totals := (p.1+1,p.2+1)

def allocations : ℕ → List Totals
  | 0 => [(0,0)]
  | m+1 =>
    let s := allocations m
    s.map sendLeft ++ s.map sendRight ++ s.map sendBoth

def tally (s : List Totals) (a b : ℕ) : ℕ :=
  (s.filter fun p => decide (p = (a,b))).length

private theorem tally_map (s : List Totals) (a b : ℕ) :
    tally (s.map sendLeft) a b = (if a = 0 then 0 else tally s (a-1) b) ∧
    tally (s.map sendRight) a b = (if b = 0 then 0 else tally s a (b-1)) ∧
    tally (s.map sendBoth) a b =
      (if a = 0 ∨ b = 0 then 0 else tally s (a-1) (b-1)) := by
  cases a <;> cases b <;>
    simp [tally,List.filter_map,Function.comp_def,sendLeft,sendRight,sendBoth,Prod.ext_iff]
  all_goals first | rfl | exact ⟨rfl,rfl⟩

theorem tally_step (m a b : ℕ) :
    tally (allocations (m+1)) a b =
      (if a = 0 then 0 else tally (allocations m) (a-1) b) +
      (if b = 0 then 0 else tally (allocations m) a (b-1)) +
      (if a = 0 ∨ b = 0 then 0 else tally (allocations m) (a-1) (b-1)) := by
  have h := tally_map (allocations m) a b
  rw [← h.1,← h.2.1,← h.2.2]
  simp [allocations,tally,add_assoc]

theorem tally_eq (m a b : ℕ) :
    tally (allocations (m+1)) a b = forkWays m a b := by
  induction m generalizing a b with
  | zero =>
    have base (u v : ℕ) : tally (allocations 0) u v = if u = 0 ∧ v = 0 then 1 else 0 := by
      by_cases h : u = 0 ∧ v = 0
      · obtain ⟨rfl,rfl⟩ := h
        rfl
      · have hn : (0,0) ≠ (u,v) := by simpa [Prod.ext_iff,eq_comm] using h
        simp [tally,allocations,hn,h]
    rw [tally_step]
    cases a <;> cases b <;> simp [base,forkWays]
  | succ m ih =>
    rw [tally_step]
    simp only [ih]
    cases a with
    | zero =>
      cases b with
      | zero => simp [forkWays]
      | succ b => cases b <;> simp [forkWays]
    | succ a =>
      cases b with
      | zero => cases a <;> simp [forkWays]
      | succ b => simp [forkWays]

theorem allocation_bound {q : ℝ} (hq : 0 ≤ q) (M a b : ℕ) :
    ∑ m ∈ range M, q^m * (tally (allocations (m+1)) (a+1) (b+1) : ℝ) ≤
      (1+2*q)*(radius q)^(a+b) := by
  simp only [tally_eq]
  exact radius_bound hq M a b

#print axioms allocation_bound
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
