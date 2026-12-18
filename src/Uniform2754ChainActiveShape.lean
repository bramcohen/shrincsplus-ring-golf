import Uniform2754ChainActive
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

def centers (s : H → Kind) (P : Finset H) :=
  (univ.filter fun j : ↥P => s j.val = .center).card

theorem allCenters (s : H → Kind) (P : Finset H) (sub : pool s .center ⊆ P) :
    centers s P = population s .center := by
  unfold centers population
  simp only [card_filter]
  rw [←Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ P) (fun j => if s j=.center then 1 else (0:ℕ))]
  have z : (∑ j : {j // j ∉ P}, if s j.val=.center then 1 else (0:ℕ)) = 0 := by
    apply sum_eq_zero
    intro j _
    exact if_neg (fun h => j.property (sub (mem_filter.mpr ⟨mem_univ _,h⟩)))
  rw [z,add_zero]
  refine sum_congr ?_ (fun j _ => rfl)
  congr 1;exact Subsingleton.elim _ _

def runs (k : Pick u b s P) (j : ↥P) := (emit k j).run
def counts (k : Pick u b s P) := population (fun j => output (emit k j))
def destCounts (size a c : ℕ) : Kind → ℕ
  | .one => a
  | .two => c
  | .center => size-a-c
  | _ => 0

omit [Fintype H] [DecidableEq H] in
theorem conservation (k : Pick u b s P) :
    counts k .one + counts k .two + counts k .center = P.card ∧
    counts k = destCounts P.card (counts k .one) (counts k .two) := by
  have out (j) : output (emit k j) = .one ∨ output (emit k j) = .two ∨ output (emit k j) = .center := by
    unfold output;split_ifs <;> simp
  have bal : counts k .one + counts k .two + counts k .center = P.card := by
    have e : (∑ _ : ↥P, (1:ℕ)) = P.card := by simp
    rw [←e]
    simp only [counts,population,card_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases out j with e|e|e <;> simp [e]
  refine ⟨bal,?_⟩
  funext c
  cases c <;> simp only [destCounts] <;> first | rfl | omega | skip
  all_goals
    unfold counts population
    rw [card_filter]
    apply sum_eq_zero
    intro j _
    rcases out j with e|e|e <;> simp [e]

omit [Fintype H] [DecidableEq H] in
theorem pattern (k : Pick u b s P) {n m : ℕ} (hn : centers s P = n) (hm : P.card=n+m) :
    arrivals (runs k) = m ∧ (occupied (runs k) 0 ↔ 0 < n) ∧
      ((∃ j, ((runs k j).atSlot 3).live = true) ↔ 0 < counts k .center) := by
  have ax (j : ↥P) := assigned (u:=u) (b:=b) (c:=s j.val) (r:=emit k j)
    (List.get_mem ..) (k j).property
  have e (j : ↥P) : (runs k j).toll=1 ↔ ¬ s j.val=.center := (ax j).2.2.1
  have f (j : ↥P) : ((runs k j).atSlot 0).central=true ↔ s j.val=.center := (ax j).2.1
  have g (j : ↥P) : output (emit k j) = .center ↔ ((runs k j).atSlot 3).live=true := by
    rw [output,(ax j).1]
    unfold runs;split_ifs <;> simp_all
  refine ⟨?_,?_,?_⟩
  · have z := card_filter_add_card_filter_not (s:=univ) (fun j : ↥P => s j.val=.center)
    unfold centers at hn
    rw [hn,card_univ,Fintype.card_coe,hm] at z
    simp only [arrivals,e];omega
  · rw [←hn,centers,card_pos]
    simp only [ChainBins.occupied,Finset.Nonempty,mem_filter,mem_univ,true_and,f]
  · rw [counts,population,card_pos]
    simp [Finset.Nonempty,g]

#print axioms pattern
end
end Uniform2754.ChainActive
