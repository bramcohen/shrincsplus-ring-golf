import Uniform2754ChainHistoryGroupSlim
import Uniform2754ChainHistoryGroupCompressed
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {A W L : Finset H}

theorem rosterCard (a : A ⊆ pool s .free) (w : W ⊆ pool s .older) (l : L ⊆ pool s .fresh) :
    (roster s A W L).card = population s .center + A.card + W.card + L.card := by
  have dis {B C : Finset H} {k h : Kind} (x : B ⊆ pool s k) (y : C ⊆ pool s h)
      (d : k ≠ h) : Disjoint B C :=
    disjoint_left.mpr fun _ g j => d (((mem_filter.mp (x g)).2).symm.trans (mem_filter.mp (y j)).2)
  have center := Subset.refl (pool s .center)
  rw [roster,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨dis center l (by decide),dis a l (by decide)⟩,dis w l (by decide)⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨dis center w (by decide),dis a w (by decide)⟩),
    card_union_of_disjoint (dis center a (by decide))]
  rfl

def extend (P : Finset H) (r : ↥P → Paired.Choice) (j : H) :=
  if h : j ∈ P then r ⟨j,h⟩ else .plain .dark

theorem emitCount (P : Finset H) (r : ↥P → Paired.Choice) (on : ∀ j, (r j).shape ≠ .dark)
    (c : Kind) : produced (extend P r) c = population (fun j => output (r j)) c := by
  simp only [produced,population,card_filter]
  rw [←Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ P)]
  have h : (∑ j : {j // j ∉ P}, if (extend P r j.val).shape ≠ .dark ∧
      output (extend P r j.val) = c then 1 else (0:ℕ)) = 0 := by
    apply sum_eq_zero
    intro j _
    simp [extend,j.property,Paired.Choice.shape]
  rw [h,add_zero]
  refine sum_congr ?_ ?_
  · congr 1; exact Subsingleton.elim _ _
  intro j _
  rw [extend,dif_pos j.property]
  simp [on]

def advance (prior seen : Kind → ℕ) (t l : ℕ) : Kind → ℕ
  | .center => seen .center
  | .two => seen .two
  | .one => prior .two + seen .one
  | .fresh => prior .one
  | .older => prior .fresh - l
  | .free => prior .free + prior .older - t

theorem destination (a : A ⊆ pool s .free) (w : W ⊆ pool s .older) (l : L ⊆ pool s .fresh)
    (r : ↥(roster s A W L) → Paired.Choice) (on : ∀ j, (r j).shape ≠ .dark) :
    population (dest s (roster s A W L) r) =
      advance (population s) (population (fun j => output (r j))) (A.card+W.card) L.card := by
  let P := roster s A W L
  let R := extend P r
  have moving (j) : (R j).shape ≠ .dark ↔ j ∈ P := by
    unfold R extend
    split
    case isTrue h => exact iff_of_true (on _) h
    case isFalse h => simp [h,Paired.Choice.shape]
  have flow (j) : dest s P r j = stepKind (s j) (R j) := by
    unfold dest stepKind
    by_cases h : j ∈ P
    · rw [dif_pos h,if_neg ((moving j).mpr h),show R j = r ⟨j,h⟩ by simp [R,extend,h]]
    rw [dif_neg h,if_pos (not_not.mp (mt (moving j).mp h))]
  have off (j) (z : s j = .one ∨ s j = .two) : (R j).shape = .dark := by
    by_contra h
    have p := (moving j).mp h
    simp only [P,roster,mem_union,pool,mem_filter,mem_univ,true_and] at p
    rcases p with ((q|q)|q)|q
    · cases z <;> simp_all
    · have := (mem_filter.mp (a q)).2;cases z <;> simp_all
    · have := (mem_filter.mp (w q)).2;cases z <;> simp_all
    · have := (mem_filter.mp (l q)).2;cases z <;> simp_all
  have live (j) (z : s j = .center) : (R j).shape ≠ .dark :=
    (moving j).mpr (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,z⟩))))
  have m : entered s R .free = A.card ∧ entered s R .older = W.card ∧ entered s R .fresh = L.card := by
    refine ⟨?_,?_,?_⟩
    all_goals
      unfold entered
      congr 1
      ext j
      have ea : j ∈ A → s j = .free := fun x => (mem_filter.mp (a x)).2
      have ew : j ∈ W → s j = .older := fun x => (mem_filter.mp (w x)).2
      have el : j ∈ L → s j = .fresh := fun x => (mem_filter.mp (l x)).2
      simp only [mem_filter,moving,P,roster,pool,mem_univ,true_and,mem_union]
      cases e : s j <;> simp [e] at ea ew el ⊢ <;> tauto
  have eq := equations s R _ flow off live
  simp only [recurred,m.1,m.2.1,m.2.2] at eq
  simp only [R,emitCount P r on] at eq
  change population (dest s P r) = _
  funext c
  rcases eq with ⟨c1,c2,c3,c4,c5,c6⟩
  cases c <;> simp only [advance] <;> first | exact c1 | exact c2 | exact c3 | exact c4 | omega

#print axioms destination
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
