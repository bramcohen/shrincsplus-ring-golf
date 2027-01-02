import HeavyModePrice2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def grossSum (l : List Transition) := (l.map fun d => gross d.2).sum

theorem flat_bound {I : Type} (xs : List I) (f : I → List Transition) (w : I → ℚ) (c : ℚ)
    (h : ∀ i, grossSum (f i) ≤ c * w i) :
    grossSum (xs.flatMap f) ≤ c * (xs.map w).sum := by
  induction xs with
  | nil => simp [grossSum]
  | cons i xs ih =>
    have plus (a b : List Transition) : grossSum (a ++ b) = grossSum a + grossSum b := by
      simp [grossSum]
    rw [List.flatMap_cons,plus,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (h i) ih

theorem split_count (xs : List ℕ) : (splitMarks xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [splitMarks,List.length_cons,pow_succ,← ih]
    generalize splitMarks xs = l
    induction l with
    | nil => rfl
    | cons m l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp [Nat.add_mul,Nat.add_comm]

theorem thin_count (xs : List ℕ) :
    ((splitMarks xs).map (fun _ => (1:ℚ))).sum = 2^xs.length := by
  rw [← Nat.cast_ofNat (R:=ℚ) (n:=2),← Nat.cast_pow,← split_count]
  induction splitMarks xs with
  | nil => simp
  | cons a l ih => simp [ih,add_comm]

theorem anon_count (n : ℕ) :
    ((List.range (n+1)).map fun a => (choose n a : ℚ)).sum = 2^n := by
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp only [choose_eq]
  exact_mod_cast Nat.sum_range_choose n

def modeList (r : Row) (t : ℕ) (s : State) (m : Marks) (i base : ℕ) :=
  (List.range (if s.pending then 3 else 1)).flatMap fun mode =>
    (moves r t s i base mode).map (fun v => (m,v))

theorem modes_le {r : Row} {s : State} (h : Counts r s) (t : ℕ) (m : Marks) (i base : ℕ) :
    grossSum (modeList r t s m i base) ≤
      factorAt s base * growth r t * (4 * pendingWeight s) := by
  unfold modeList
  refine (flat_bound _ _ (fun mode => (modeFactor r t s mode : ℚ))
    (factorAt s base * growth r t) ?_).trans ?_
  · intro mode
    simpa only [grossSum,List.map_map,Function.comp_def,grossList] using
      moves_le h t i base mode
  · exact mul_le_mul_of_nonneg_left (mode_total r t s)
      (mul_nonneg (by unfold factorAt; positivity) (growth_nn _ _))

#print axioms flat_bound
#print axioms split_count
#print axioms thin_count
#print axioms anon_count
#print axioms modes_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
