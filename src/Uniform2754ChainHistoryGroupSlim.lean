import Uniform2754ChainHistoryGroupRates
import Uniform2754ChainHistoryGroupQuiet
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
section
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

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

abbrev Pick (u b : ℕ) (s : H → Kind) (P : Finset H) :=
  (j : ↥P) → {k : Fin (choices u b (s j.val)).length // ((choices u b (s j.val)).get k).shape ≠ .dark}

def shrink (k : Keys u b s) (h : k ∈ exactKeys u b s P) : Pick u b s P :=
  fun j => ⟨k j.val, ((mem_filter.mp h).2 j.val).mpr j.property⟩

theorem shrinkSum (u b : ℕ) (s : H → Kind) (P : Finset H) (sub : pool s .center ⊆ P)
    (F : Keys u b s → ℚ) (f : Pick u b s P → ℚ)
    (cost : ∀ k, ∀ hk : k ∈ exactKeys u b s P, F k = f (shrink k hk)) :
    (∑ k ∈ exactKeys u b s P, F k) = ∑ t, f t := by
  have hm (j) (h : j ∉ P) : s j ≠ .center := fun z => h (sub (mem_filter.mpr ⟨mem_univ _,z⟩))
  refine sum_bij (fun k hk => shrink k hk) (fun _ _ => mem_univ _) ?_ ?_ cost
  · intro k hk l hl eq
    funext j
    by_cases jh : j ∈ P
    · exact congrArg Subtype.val (congrFun eq ⟨j,jh⟩)
    apply (uniqueQuiet u b (hm j jh)).unique
    · exact not_not.mp fun a => jh (((mem_filter.mp hk).2 j).mp a)
    exact not_not.mp fun a => jh (((mem_filter.mp hl).2 j).mp a)
  intro t _
  let k : Keys u b s := fun j => if h : j ∈ P then (t ⟨j,h⟩).val
    else (uniqueQuiet u b (hm j h)).exists.choose
  have hk : k ∈ exactKeys u b s P := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun j => ?_⟩
    unfold route k
    split
    case isTrue h => exact iff_of_true (t ⟨j,h⟩).property h
    case isFalse h => exact iff_of_false (not_not.mpr (uniqueQuiet u b (hm j h)).exists.choose_spec) h
  exact ⟨k,hk,by funext j;apply Subtype.ext;simp [shrink,k,j.property]⟩

def emit (t : Pick u b s P) (j : ↥P) := (choices u b (s j.val)).get (t j).val

def dest (s : H → Kind) (P : Finset H) (r : ↥P → Paired.Choice) (j : H) :=
  if h : j ∈ P then output (r ⟨j,h⟩) else shift (s j)

def slim (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool)
    (d : Fin 4) (G : Table H) (i : ℕ) :=
  ∑ t : Pick u b s P,
    (∏ j : ↥P, localCost sw sh d (s j.val) (emit t j)) *
      ((∑ z, row b (fun j => (emit t j).run) z i (G (dest s P (emit t)))) / (radix b:ℚ)^P.card)

theorem trim (k : Keys u b s) (hk : k ∈ exactKeys u b s P)
    (sw sh : Bool) (d : Fin 4) (G : Table H) (i : ℕ) :
    (∏ j, localCost sw sh d (s j) (route k j)) * weight b i s G (route k) =
    (∏ j : ↥P, localCost sw sh d (s j.val) (emit (shrink k hk) j)) *
      ((∑ z, row b (fun j => (emit (shrink k hk) j).run) z i (G (dest s P (emit (shrink k hk))))) /
        (radix b:ℚ)^P.card) := by
  have off (j) (n : j ∉ P) : (route k j).shape = .dark :=
    not_not.mp fun a => n (((mem_filter.mp hk).2 j).mp a)
  have quiet (j) (n : j ∉ P) : (route k j).run = .dark := by
    have eq := off j n
    cases h : route k j <;> simp [h,Paired.Choice.shape,Paired.Choice.run] at eq ⊢
    exact eq
  have out : (fun j => stepKind (s j) (route k j)) = dest s P (emit (shrink k hk)) := by
    funext j
    by_cases h : j ∈ P
    · rw [stepKind,if_neg (((mem_filter.mp hk).2 j).mpr h),dest,dif_pos h];rfl
    rw [stepKind,if_pos (off j h),dest,dif_neg h]
  congr 1
  · rw [←Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ P)]
    have h : (∏ j : {j // j ∉ P}, localCost sw sh d (s j.val) (route k j.val)) = 1 :=
      prod_eq_one fun j _ => by rw [localCost,if_pos (off _ j.property)]
    rw [h,mul_one]
    refine prod_congr ?_ (fun _ _ => rfl)
    congr 1;exact Subsingleton.elim _ _
  rw [weight,out]
  exact quietAverage b i P (fun j => (route k j).run) _ quiet

theorem subtotalSlim (u b : ℕ) (s : H → Kind) (d : Fin 4) (G : Table H) (i : ℕ)
    {A W L : Finset H} (a : A ⊆ pool s .free) (w : W ⊆ pool s .older) (l : L ⊆ pool s .fresh) :
    subtotal u b s (fun _ => d) G i A W L =
      slim u b s (roster s A W L) (spikeW A.card W.card L.card) (spikeH L.card) d G i := by
  unfold subtotal slim
  rw [←sum_subset (rosterSub a w l) (fun k hk bad => by rw [forcedZero k hk bad,zero_mul])]
  apply shrinkSum
  · exact fun j hj => mem_union_left _ (mem_union_left _ (mem_union_left _ hj))
  exact fun k hk => trim k hk _ _ _ _ _

#print axioms subtotalSlim
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
