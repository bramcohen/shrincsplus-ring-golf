import Uniform2754IncompleteSeedRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)

open _root_.Uniform2754.IncompleteWordZeta _root_.Uniform2754.IncompleteWord

def selected (S : ℕ) (f : ℕ → ℚ≥0) := ∑ M ∈ range 16, if M &&& S = S then f M else 0

theorem selected_add (S : ℕ) (f g : ℕ → ℚ≥0) :
    selected S (fun m => f m + g m) = selected S f + selected S g := by
  unfold selected
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  split <;> simp

theorem selected_run (p : ℕ → ℚ≥0) (S : ℕ) (hS : S < 16) (r : Run) (hr : r.valid)
    (s : Bool) : selected S (fun m => runLaw p r m s) = if survives r = s then kept p S r else 0 :=
  run_kept p S hS r hr s

theorem starting (p : ℕ → ℚ≥0) (S : ℕ) (hS : S < 16) (s : Bool) :
    zL (live p 0) S s = if s then kept p S (.initial 4) else (still4.map (kept p S)).sum := by
  change selected S (fun m => live p 0 m s) = _
  simp only [←initialLaw,sum_range_succ,sum_range_zero,zero_add]
  cases s <;>
    simp [selected_add,survives,still4,
      selected_run p S hS (.initial 0) (by norm_num [Run.valid]),
      selected_run p S hS (.initial 1) (by norm_num [Run.valid]),
      selected_run p S hS (.initial 2) (by norm_num [Run.valid]),
      selected_run p S hS (.initial 3) (by norm_num [Run.valid]),
      selected_run p S hS (.initial 4) (by norm_num [Run.valid])]
  ring

theorem arriving (p : ℕ → ℚ≥0) (one : ∑ m ∈ range 16, p m = 1)
    (S : ℕ) (hS : S < 16) (s : Bool) :
    zL (unitFresh p) S s =
      if s then (thru4.map (kept p S)).sum else (new4.map (kept p S)).sum := by
  change selected S (fun m => unitFresh p m s) = _
  simp only [unitFresh,freshLaw,zero_add,one_mul,←freshRuns p one,
    sum_range_succ,sum_range_zero]
  cases s <;>
    simp [selected_add,survives,thru4,new4,
      selected_run p S hS (.visit 0) (by norm_num [Run.valid]),
      selected_run p S hS (.visit 1) (by norm_num [Run.valid]),
      selected_run p S hS (.visit 2) (by norm_num [Run.valid]),
      selected_run p S hS (.visit 3) (by norm_num [Run.valid]),
      selected_run p S hS (.send 0) (by norm_num [Run.valid]),
      selected_run p S hS (.send 1) (by norm_num [Run.valid]),
      selected_run p S hS (.send 2) (by norm_num [Run.valid]),
      selected_run p S hS (.send 3) (by norm_num [Run.valid]),
      selected_run p S hS (.joins 0 1) (by norm_num [Run.valid]),
      selected_run p S hS (.joins 0 2) (by norm_num [Run.valid]),
      selected_run p S hS (.joins 0 3) (by norm_num [Run.valid]),
      selected_run p S hS (.joins 0 4) (by norm_num [Run.valid]),
      selected_run p S hS (.joins 1 2) (by norm_num [Run.valid]),
      selected_run p S hS (.joins 1 3) (by norm_num [Run.valid]),
      selected_run p S hS (.joins 1 4) (by norm_num [Run.valid]),
      selected_run p S hS (.joins 2 3) (by norm_num [Run.valid]),
      selected_run p S hS (.joins 2 4) (by norm_num [Run.valid]),
      selected_run p S hS (.joins 3 4) (by norm_num [Run.valid])] <;> ring

#print axioms starting
#print axioms arriving
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
