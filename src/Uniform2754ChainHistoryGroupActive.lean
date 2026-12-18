import Uniform2754ChainHistoryGroupRates
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {A W L : Finset H}

theorem centerMust (u b : ℕ) (k : Fin (choices u b .center).length) :
    ((choices u b .center).get k).shape ≠ .dark := by
  have m := List.get_mem (choices u b .center) k
  simp only [choices,if_true,rootRuns,List.mem_map] at m
  obtain ⟨_,⟨j,_,rfl⟩,e⟩ := m
  change Paired.Choice.plain (.initial j) = (choices u b .center).get k at e
  rw [←e]; simp [Paired.Choice.shape]

theorem uniqueQuiet (u b : ℕ) {c : Kind} (h : c ≠ .center) :
    ∃! k : Fin (choices u b c).length, ((choices u b c).get k).shape = .dark := by
  unfold choices
  rw [if_neg h,List.map_cons]
  refine ⟨⟨0,Nat.succ_pos _⟩,rfl,?_⟩
  rintro ⟨_|j,hj⟩ eq
  · rfl
  let U := activeRuns (starts u b) false ++ activeRuns (starts u b) true
  have n : j < (U.map Paired.Choice.plain).length := Nat.lt_of_succ_lt_succ hj
  change ((U.map Paired.Choice.plain).get ⟨j,n⟩).shape = .dark at eq
  obtain ⟨r,hr,e⟩ := List.mem_map.mp (List.get_mem (U.map Paired.Choice.plain) ⟨j,n⟩)
  rw [←e] at eq
  rcases List.mem_append.mp hr with m|m <;> exact False.elim ((Frame.activeTraits m).1 eq)

def roster (s : H → Kind) (A W L : Finset H) := pool s .center ∪ A ∪ W ∪ L

def exactKeys (u b : ℕ) (s : H → Kind) (P : Finset H) :=
  (univ : Finset (Keys u b s)).filter fun k => ∀ j, (route k j).shape ≠ .dark ↔ j ∈ P

theorem rosterSub (a : A ⊆ pool s .free) (w : W ⊆ pool s .older) (l : L ⊆ pool s .fresh) :
    exactKeys u b s (roster s A W L) ⊆ sector u b s A W L := by
  intro k hk
  have yes := (mem_filter.mp hk).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
  all_goals
    ext j
    have ea : j ∈ A → s j = .free := fun x => (mem_filter.mp (a x)).2
    have ew : j ∈ W → s j = .older := fun x => (mem_filter.mp (w x)).2
    have el : j ∈ L → s j = .fresh := fun x => (mem_filter.mp (l x)).2
    simp only [active,mem_filter,yes,roster,pool,mem_univ,true_and,mem_union]
    cases e : s j <;> simp [e] at ea ew el ⊢ <;> tauto

theorem forcedZero (k : Keys u b s) (hk : k ∈ sector u b s A W L)
    (bad : k ∉ exactKeys u b s (roster s A W L)) (sw sh : Bool) (t : H → Fin 4) :
    (∏ j, localCost sw sh (t j) (s j) (route k j)) = 0 := by
  obtain ⟨rfl,rfl,rfl⟩ := (mem_filter.mp hk).2
  simp only [exactKeys,mem_filter,mem_univ,true_and,not_forall] at bad
  obtain ⟨j,hj⟩ := bad
  have haveC : s j = .center → (route k j).shape ≠ .dark := by
    have aux (c : Kind) (n : Fin (choices u b c).length) (e : c = .center) :
        ((choices u b c).get n).shape ≠ .dark := by subst c;exact centerMust u b n
    exact aux (s j) (k j)
  apply prod_eq_zero (mem_univ j)
  simp only [roster,active,pool,mem_union,mem_filter,mem_univ,true_and] at hj
  cases e : s j <;> by_cases y : (route k j).shape=.dark <;>
    simp [e,y,localCost,normalizedRate] at haveC hj ⊢

#print axioms uniqueQuiet
#print axioms forcedZero
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
