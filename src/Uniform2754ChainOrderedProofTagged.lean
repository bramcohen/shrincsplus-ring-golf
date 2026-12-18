import Alias29PinFlexTotal
import Uniform2754ChainOrderedProofCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Partial Reentry.Partial.Flex
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
variable {I X : Type} [Fintype I] [DecidableEq I] {w : Path}

def badge (i : I) : X ↪ I × X := ⟨fun x => (i,x),fun _ _ h => congrArg Prod.snd h⟩

theorem taggedInput (i : I) (P : I → X → Path) (U : Finset X)
    (g : Status) (W : Bool → ℚ) (h : Input (P i) w U g W) :
    Input (fun z : I × X => P z.1 z.2) w (U.map (badge i)) g W := by
  refine ⟨h.basic,h.low,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨y,m,rfl⟩ := mem_map.mp ha
    exact h.start y m
  · intro r hr c
    rw [Reentry.Partial.pool,filter_map,card_map]
    exact h.runs r hr c
  · intro y hy
    rw [filter_map,card_map]
    exact h.guard y hy
  intro e he
  let f : X × PhysicalRanks.Column ↪ (I × X) × PhysicalRanks.Column :=
    ⟨fun z => ((i,z.1),z.2),by intro a b eq;exact Prod.ext (congrArg (fun z => z.1.2) eq) (congrArg (fun z : (I × X) × PhysicalRanks.Column => z.2) eq)⟩
  have eq : U.map (badge i) ×ˢ (univ : Finset PhysicalRanks.Column) = (U ×ˢ univ).map f := by
    ext z
    rcases z with ⟨⟨j,x⟩,c⟩
    constructor
    · intro h
      obtain ⟨a,q,m⟩ := mem_map.mp (mem_product.mp h).1
      exact mem_map.mpr ⟨(a,c),mem_product.mpr ⟨q,mem_univ _⟩,Prod.ext m rfl⟩
    intro h
    obtain ⟨⟨a,c'⟩,m,q⟩ := mem_map.mp h
    have b : (i,a)=(j,x) := congrArg (fun z : (I × X) × PhysicalRanks.Column => z.1) q
    exact mem_product.mpr ⟨mem_map.mpr ⟨a,(mem_product.mp m).1,b⟩,mem_univ _⟩
  rw [Reentry.Partial.bandBox,eq,filter_map,card_map]
  exact h.marks e he

theorem separateTable (P : I → X → Path) (U : I → Finset X)
    (g : I → Status) (W : I → Bool → ℚ) (h : ∀ i, Input (P i) w (U i) (g i) (W i)) :
    (∑ a ∈ Fintype.piFinset U, avg (finalMean w (fun i => P i (a i)))) ≤
      Reentry.Partial.Flex.amount W g table8 := by
  have b := Reentry.Partial.Flex.finalCost (fun i => taggedInput i P (U i) _ _ (h i)) table8 (fun _ _ _ => le_rfl)
  refine le_trans (le_of_eq ?_) b
  refine sum_bij' (fun y _ i => (i,y i)) (fun z _ i => (z i).2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    exact Fintype.mem_piFinset.mpr fun i => mem_map.mpr ⟨y i,Fintype.mem_piFinset.mp hy i,rfl⟩
  · intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨a,m,q⟩ := mem_map.mp (Fintype.mem_piFinset.mp hz i)
    rw [←q]
    exact m
  · exact fun _ _ => rfl
  intro z hz
  funext i
  obtain ⟨a,m,q⟩ := mem_map.mp (Fintype.mem_piFinset.mp hz i)
  change (i,(z i).2)=z i
  rw [←q]
  rfl
#print axioms separateTable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Paths

open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

open Reentry.Partial Reentry.Uniform2754.HighSource Paired
variable {I X : Type} [Fintype I] [DecidableEq I] {w : Path}

def trailPrice (g : I → Status) (r : I → ℚ) :=
  ∑ s ∈ (Flex.others g).powerset,(∏ i ∈ s,r i) * table8 (Flex.centers g).card s.card

theorem taggedPrice (P : I → X → Path) (U : I → Finset X)
    (g : I → Status) (M r : I → ℚ)
    (h : ∀ i, Flex.Input (P i) w (U i) (g i) (fun b => if b then M i*r i else M i)) :
    (∑ a ∈ Fintype.piFinset U, avg (finalMean w (fun i => P i (a i)))) ≤
      (∏ i,M i) * trailPrice g r := by
  refine (separateTable P U g _ h).trans_eq ?_
  unfold Flex.amount trailPrice
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have c : (∏ i,M i) = (∏ i ∈ Flex.centers g,M i)*(∏ i ∈ Flex.others g,M i) :=
    (prod_filter_mul_prod_filter_not univ (fun i => (g i).live=true) M).symm
  rw [c,←prod_sdiff (mem_powerset.mp hs),Flex.weight]
  simp only [Bool.false_eq_true,if_false,if_true,prod_mul_distrib]
  ring

def normalized (k f : ℕ) := table8 k f / f.factorial

omit [Fintype I] [DecidableEq I] in
theorem reuseCount (V : Finset I) (r : I → ℚ) (k s f : ℕ) :
    (∑ A ∈ V.powersetCard f,(∏ a ∈ A,r a) * table8 k (s+A.card)) =
      (s+f).descFactorial s * orderedCost V r f * normalized k (s+f) := by
  have eq := Nat.factorial_mul_descFactorial (show s ≤ s+f by omega)
  rw [Nat.add_sub_cancel_left] at eq
  have c : (f.factorial:ℚ) * (s+f).descFactorial s = (s+f).factorial := by exact_mod_cast eq
  rw [normalized,orderedCost,subsetCost]
  have q : (∑ A ∈ V.powersetCard f,(∏ a ∈ A,r a) * table8 k (s+A.card)) =
      (∑ A ∈ V.powersetCard f,∏ a ∈ A,r a) * table8 k (s+f) := by
    rw [sum_mul]
    refine sum_congr rfl fun A h => ?_
    rw [(mem_powersetCard.mp h).2]
  rw [q,←mul_assoc,mul_comm ((s+f).descFactorial s:ℚ),c]
  have p : ((s+f).factorial:ℚ) ≠ 0 := by positivity
  field_simp
#print axioms taggedPrice
#print axioms reuseCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Paths

open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

open Reentry.Partial Reentry.Uniform2754.HighSource Paired
variable {I : Type} [Fintype I] [DecidableEq I]
omit [Fintype I] in
theorem breakup (A B : Finset I) (h : Disjoint A B) (f : Finset I → ℚ) :
    (∑ S ∈ (A ∪ B).powerset, f S) = ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset, f (X ∪ Y) := by
  rw [←sum_product']
  refine sum_bij' (fun S _ => (S ∩ A,S ∩ B)) (fun z _ => z.1 ∪ z.2) ?_ ?_ ?_ ?_ ?_
  · exact fun S _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr inter_subset_right⟩
  · exact fun z hz => mem_powerset.mpr (union_subset_union (mem_powerset.mp (mem_product.mp hz).1)
        (mem_powerset.mp (mem_product.mp hz).2))
  · exact fun S hs => (inter_union_distrib_left S A B).symm.trans (inter_eq_left.mpr (mem_powerset.mp hs))
  · rintro ⟨X,Y⟩ hz
    have u : X ⊆ A := mem_powerset.mp (mem_product.mp hz).1
    have v : Y ⊆ B := mem_powerset.mp (mem_product.mp hz).2
    apply Prod.ext <;> simp only [union_inter_distrib_right,inter_eq_left.mpr u,inter_eq_left.mpr v,
      disjoint_iff_inter_eq_empty.mp (h.symm.mono_left v),
      disjoint_iff_inter_eq_empty.mp (h.mono_left u),union_empty,empty_union]
  exact fun S hs => congrArg f ((inter_union_distrib_left S A B).symm.trans
    (inter_eq_left.mpr (mem_powerset.mp hs))).symm

def menuFee (R V : Finset I) (rate : I → ℚ) (k : ℕ) :=
  ∑ S ∈ R.powerset, (∏ a ∈ S, rate a) *
    ∑ f ∈ range (V.card+1), ((S.card+f).descFactorial S.card:ℚ) *
       orderedCost V rate f * normalized k (S.card+f)

theorem foldTrail (R V : Finset I) (rate : I → ℚ) (g : I → Status)
    (split : Flex.others g = R ∪ V) (sep : Disjoint R V) :
    trailPrice g rate = menuFee R V rate (Flex.centers g).card := by
  rw [trailPrice,split,breakup _ _ sep,menuFee]
  refine sum_congr rfl fun S hs => ?_
  have aux : ∀ T ∈ V.powerset, Disjoint S T :=
    fun T ht => sep.mono (mem_powerset.mp hs) (mem_powerset.mp ht)
  calc
    _ = (∏ a ∈ S,rate a) * ∑ T ∈ V.powerset,
        (∏ a ∈ T,rate a) * table8 (Flex.centers g).card (S.card+T.card) := by
      rw [mul_sum]
      refine sum_congr rfl fun T ht => ?_
      rw [card_union_of_disjoint (aux T ht),prod_union (aux T ht),mul_assoc]
    _ = _ := by rw [sum_powerset];simp_rw [reuseCount]
#print axioms foldTrail
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
