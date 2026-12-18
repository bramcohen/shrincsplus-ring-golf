import Uniform2754ChainRepairBand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}

def depthKey (u : Ticket) := band u.j u.n
def capacity (s : ℕ) (d : Fin 4) (j : ℕ) := 2^(9-j)-2^(9-cut s d)
def ready (s : ℕ) (d : Fin 4) (a : H → Contacts.Path) (w : Contacts.Path)
    (A V : Finset H) (t : H → Ticket) (j g : ℕ) :=
  Disjoint A V ∧ g ≤ ∑ i∈V,(t i).credit (cut s d) ∧
    ∀ i∈V,Repair.legal s d (t i) ∧ (t i).keeps s (a i) w ∧ (t i).j≠0 ∧ (0 < g → j ≤ depthKey (t i))

def firstClass (t : H → Ticket) (V : Finset H) (j : ℕ) :=
  V.filter (fun i => depthKey (t i)=j)

def step (j r m : ℕ) := if m=r then j else j+1

theorem advance (e : ready s d a w A V t j g) (pos : 0<g) (live : j < cut s d) (r : ℕ) :
    ∃ U ⊆ firstClass t V j, U.card ≤ r ∧
      (U.card=0 ∨ (U.card-1)*capacity s d j < g) ∧
      ready s d a w (A∪U) (V \ U) t (step j r U.card) (g-U.card*capacity s d j) := by
  let F := firstClass t V j
  let c := capacity s d j
  have nz : 0<c := by
    have h : cut s d≤8 := by unfold cut;split <;> omega
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 9-cut s d < 9-j))
  let m := min F.card (min r ((g-1)/c+1))
  have le : m ≤ F.card := min_le_left ..
  obtain ⟨U,sub,eq⟩ := Finset.exists_subset_card_eq le
  have sm : U⊆V := sub.trans (filter_subset _ _)
  have sized : U.card≤r := by unfold m at eq;omega
  refine ⟨U,sub,sized,?_,?_,?_,?_⟩
  · right
    have bound : (U.card-1)*c ≤ g-1 := (Nat.le_div_iff_mul_le nz).mp (Nat.sub_le_iff_le_add.mpr (eq.le.trans ((min_le_right ..).trans (min_le_right ..))))
    exact lt_of_le_of_lt bound (by omega)
  · rw [disjoint_union_left]
    exact ⟨disjoint_of_subset_right sdiff_subset e.1,disjoint_left.mpr (fun _ hi hs => (mem_sdiff.mp hs).2 hi)⟩
  · have chunk : ∑ i ∈ U,(t i).credit (cut s d)=U.card*c := by
      rw [←smul_eq_mul,←sum_const]
      refine sum_congr rfl fun i hi => ?_
      have h := legalBand (e.2.2 i (sm hi)).1
      have same : depthKey (t i) = j := (mem_filter.mp (sub hi)).2
      unfold c capacity;rw [←same]
      exact h.2.2.1
    have payment := e.2.1
    rw [←sum_sdiff sm,chunk] at payment
    exact Nat.sub_le_iff_le_add.mpr payment
  intro i hi
  obtain ⟨x,b⟩ := mem_sdiff.mp hi
  obtain ⟨l,mk,f,k⟩ := e.2.2 i x
  refine ⟨l,mk,f,?_⟩
  intro openGoal
  have priority := k pos
  unfold step
  split
  · exact priority
  next small =>
    by_cases z : U.card=F.card
    · have all := eq_of_subset_of_card_le sub z.ge
      have ne : depthKey (t i)≠j := fun he => b (all.symm ▸ (mem_filter.mpr ⟨x,he⟩ : i∈F))
      omega
    have wp : g ≤ U.card*c := by
      have r : (g-1)/c<U.card := by unfold m at eq;omega
      have p := (Nat.div_lt_iff_lt_mul nz).mp r
      omega
    change 0 < g-U.card*c at openGoal
    omega
#print axioms advance
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
