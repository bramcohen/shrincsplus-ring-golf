import Uniform2754ChainBinsPacked
import Uniform2754ChainHistoryGroupCounted
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {s : H → Kind} {A W L : Finset H}

def lowPrice (u b : ℕ) (s : H → Kind) (P : Finset H) (f : ℕ → ℚ) :=
  ∑ k : Pick u b s P, (∏ j : ↥P, base (s j.val) (Group.emit k j)) *
    rankPrice b (Group.emit k) * f (population (fun j => output (Group.emit k j)) .center)

omit [DecidableEq H] in
theorem follows_eq (s : H → Kind) (r : H → Paired.Choice) :
    population (fun j => stepKind (s j) (r j)) .center = follows r := by
  unfold population follows produced
  congr 1
  ext j
  rw [mem_filter,mem_filter];simp only [mem_univ,true_and,stepKind]
  split
  · rename_i h
    cases s j <;> simp [Paired.ChainHistory.shift,h]
  simp_all

theorem scalarWeightEq (b : ℕ) (s : H → Kind) (r : H → Paired.Choice) (f : ℕ → ℚ) :
    Group.weight b 0 s (counted (fun v _ => f (v .center))) r = rankPrice b r * f (follows r) := by
  unfold Group.weight counted
  simp only [rowConst,follows_eq,←sum_mul]
  exact (div_mul_eq_mul_div _ _ _).symm

theorem lowEq (a : A ⊆ Group.pool s .free) (w : W ⊆ Group.pool s .older)
    (l : L ⊆ Group.pool s .fresh) (u b : ℕ) (d : ℚ) (T : ℕ → ℚ) :
    scalarBill u b s A W L d T true =
      lowPrice u b s (roster s A W L) (survivalCost d T (population s .center) (A.card+W.card+L.card)) := by
  unfold scalarBill lowPrice
  rw [←sum_subset (rosterSub a w l) (fun k hk bad => by
    unfold base; dsimp only; rw [forcedZero k hk bad false false (fun _ => 0),zero_mul,zero_mul])]
  apply shrinkSum
  · exact fun j hj => mem_union_left _ (mem_union_left _ (mem_union_left _ hj))
  intro k hk
  let f := survivalCost d T (population s .center) (A.card+W.card+L.card)
  have h := trim k hk false false 0 (counted (fun v _ => f (v .center))) 0
  rw [scalarWeightEq] at h
  unfold counted at h
  rw [Group.destination a w l (Group.emit (shrink k hk)) (fun j => ((shrink k hk) j).property)] at h
  simp only [rowConst,←sum_mul,Group.advance] at h
  dsimp only
  unfold base rankPrice
  rw [mul_assoc]
  unfold rankPrice at h
  rw [if_pos rfl,h]
  rw [Fintype.card_coe,mul_assoc,div_mul_eq_mul_div]

theorem countCenter (s : H → Kind) {P : Finset H} (h : Group.pool s .center ⊆ P) :
    (univ.filter fun j : ↥P => s j.val = .center).card = population s .center := by
  simp only [population,card_filter]
  rw [←Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ P)]
  have q : (∑ j : {j // j ∉ P}, if s j.val=.center then 1 else (0:ℕ)) = 0 := by
    apply sum_eq_zero
    intro j _
    exact if_neg (fun e => j.property (h (mem_filter.mpr ⟨mem_univ _,e⟩)))
  rw [q,add_zero]
  congr 2;exact Subsingleton.elim _ _

#print axioms lowEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
