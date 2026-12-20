import Uniform2754HighSourceOrderedEventOrdTransferCollect

/-! Compute a site's coefficient from its own slots only. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest

def evalSlots : List Bool → (Totals → ℕ) → ℕ
  | [], g => g (0,0)
  | r::rs, g => evalSlots rs (actions r g)

variable {ι : Type} [DecidableEq ι]

def ownSlots (i : ι) (s : List (ι × Bool)) :=
  (s.filter fun p => decide (p.1 = i)).map Prod.snd

theorem own_slots (i : ι) (s : List (ι × Bool)) (g : Totals → ℕ) :
    localsAt i s g = evalSlots (ownSlots i s) g := by
  induction s generalizing g with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨j,r⟩ := p
    by_cases h : j = i
    · subst j
      simp [ownSlots,localsAt,evalSlots,ih]
    · simp [ownSlots,localsAt,ih,h,Ne.symm h]

theorem many_slots (k : ℕ) (g : Totals → ℕ) :
    evalSlots (List.replicate k true) g = ((allocations k).map g).sum := by
  induction k generalizing g with
  | zero => simp [evalSlots,allocations]
  | succ k ih =>
    rw [List.replicate_succ,evalSlots,ih]
    unfold actions choices
    simp [allocations,Function.comp_def]

private theorem count_probe (s : List Totals) (a : Totals) :
    (s.map (probe a)).sum = tally s a.1 a.2 := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    by_cases h : p = a <;> simp [probe,tally,h,add_comm] at ih ⊢ <;> omega

def slotTypes (d : Supply) (m : ℕ) : List Bool :=
  match d with
  | .vacant => []
  | .single => [false]
  | .hidden => List.replicate (m+1) true

theorem eval_types (d : Supply) (m : ℕ) (a : Totals) :
    evalSlots (slotTypes d m) (probe a) = ways d m a.1 a.2 := by
  obtain ⟨x,y⟩ := a
  cases d with
  | vacant => simp [evalSlots,slotTypes,ways,probe,eq_comm]
  | single =>
    simp [evalSlots,slotTypes,actions,choices,sendLeft,sendRight,sendBoth,probe,ways]
    split_ifs <;> omega
  | hidden => rw [slotTypes,many_slots,count_probe]; rfl

theorem matches_of_types (s : List (ι × Bool)) (d : ι → Supply) (m : ι → ℕ)
    (h : ∀ i, ownSlots i s = slotTypes (d i) (m i)) : MatchesSlots s d m := by
  intro i a
  rw [own_slots,h,eval_types]

#print axioms matches_of_types
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
