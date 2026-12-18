import Uniform2754ChainHistoryGroupActive
import Uniform2754ChainHistoryGroupQuiet
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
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
