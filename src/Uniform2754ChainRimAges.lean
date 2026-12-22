import Uniform2754ChainRimGuide
import Uniform2754ChainRimCells
import Uniform2754ChainRimPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p

theorem aliveEqual (p b : H → Run) (g : H → Status) (j : H) :
    BatchData.active g (Choice.plain ∘ p) b j ↔
      (Cohorts.moved 8 (Cohorts.moved 7 g p) b j).live = true := by
  simp only [BatchData.active,Wide.plainAfter,Cohorts.moved,afterwards,Function.comp_apply,Status.after]
  split_ifs <;> rfl

theorem lastCount (p b : H → Run) (g : H → Status) :
    Fintype.card {j : H // BatchData.active g (Choice.plain ∘ p) b j} =
      (Cohorts.live (Cohorts.moved 8 (Cohorts.moved 7 g p) b)).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp [aliveEqual,Cohorts.live]

theorem darkCount (p b : H → Run) (g : H → Status) :
    Fintype.card (darkLabels g (Choice.plain ∘ p) b) =
      Fintype.card H - (Cohorts.live (Cohorts.moved 8 (Cohorts.moved 7 g p) b)).card := by
  rw [← lastCount]
  exact Fintype.card_subtype_compl _

theorem ageOutside (h : Clear g (Choice.plain ∘ p) b)
    (j : darkLabels g (Choice.plain ∘ p) b) (off : j.val ∉ CO) :
    aged g (Choice.plain ∘ p) b j = 1 := by
  have nl : (status g (Choice.plain ∘ p) b j.val).live ≠ true := j.property
  have l : ∃ n i a m, 7 ≤ n ∧ status g (Choice.plain ∘ p) b j.val = .released n i a m := by
    simp only [status,Wide.plainAfter,afterwards,Function.comp_apply,Status.after] at nl ⊢
    simp only [Assignment.common,openOwners,mem_filter,mem_univ,Function.comp_apply,Choice.plain.injEq] at off
    by_cases x : b j.val = .dark
    · have y : p j.val ≠ .dark := fun y => off ⟨trivial,y,x⟩
      rw [if_pos (show (Choice.plain (b j.val)).shape = .dark from x),if_neg (show (Choice.plain (p j.val)).shape ≠ .dark from y)] at nl ⊢
      split <;> first | exact ⟨7,_,_,_,by decide,rfl⟩ | (simp_all only [if_true,Status.live]; contradiction)
    rw [if_neg (show (Choice.plain (b j.val)).shape ≠ .dark from x)] at nl ⊢
    split <;> first | exact ⟨8,_,_,_,by decide,rfl⟩ | (simp_all only [if_true,Status.live]; contradiction)
  obtain ⟨n,i,a,m,hn,e⟩ := l
  unfold aged
  rw [e]
  split
  · rfl
  unfold high
  rw [e,endUnits,if_neg (show ¬4*n+i+1+11 ≤ 36 by omega)]
  rfl

theorem ageInside (h : Clear g (Choice.plain ∘ p) b) (ok : Well 7 g) (j : ↥CO) :
    aged g (Choice.plain ∘ p) b (pool h j) =
      if j.val ∈ Cohorts.released 6 g then 1 else 0 := by
  have e := commonStatus g j.property
  change status g (Choice.plain ∘ p) b (pool h j).val = g j.val at e
  have dom := ok.ready j.val
  unfold aged
  rw [e]
  cases f : g j.val with
  | pending | centered => simp [high,e,f,endUnits,Cohorts.released]
  | released a t w m =>
    rw [f] at dom
    have ha : a < 7 := dom.1
    have ht : t < 4 := dom.2.1
    by_cases k : a = 6
    · subst a; rw [if_pos (show j.val ∈ Cohorts.released 6 g from mem_filter.mpr ⟨mem_univ _,t,w,m,f⟩)];rfl
    have safe : 4*a+t+1+11 ≤ 36 := by omega
    rw [if_neg (show j.val ∉ Cohorts.released 6 g by simp [Cohorts.released,f,k])]
    split
    · rename_i e'; exact (k (Status.released.inj e').1).elim
    simp [high,e,f,endUnits,Cohorts.released,safe,k]

#print axioms ageInside
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p


theorem ageTotal (h : Clear g (Choice.plain ∘ p) b) (ok : Well 7 g) :
    (∑ j,aged g (Choice.plain ∘ p) b j) =
     Fintype.card H - (Cohorts.live (Cohorts.moved 8 AF b)).card - (CO).card +
       (univ.filter (fun j : ↥CO => j.val ∈ Cohorts.released 6 g)).card := by
  let S := univ.image (pool h)
  have eq := sum_add_sum_compl S (aged g (Choice.plain ∘ p) b)
  have ey : (∑ j ∈ Sᶜ,aged g (Choice.plain ∘ p) b j) = Sᶜ.card := by
    refine (sum_congr rfl (g:=fun _ => (1:ℕ)) ?_).trans (by simp)
    intro j hj
    apply ageOutside h
    intro mem
    exact (mem_compl.mp hj) (mem_image.mpr ⟨⟨_,mem⟩,mem_univ _,Subtype.ext rfl⟩)
  rw [←eq,ey,add_comm,card_compl,darkCount]
  unfold S
  rw [sum_image (pool h).injective.injOn,card_image_of_injective _ (pool h).injective,card_univ,Fintype.card_coe]
  simp only [ageInside h ok,←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem restrictedCard (C B : Finset H) :
    (univ.filter fun j : ↥C => j.val ∈ B).card = (B ∩ C).card := by
  rw [←card_image_of_injective _ (Subtype.val_injective (p:=fun j => j ∈ C))]
  congr 1
  ext x
  simp [and_comm]

theorem restrictedRelease {k : ℕ} (lt : k<7) :
    Cohorts.released k g ∩ CO = Cohorts.released k AF \ entered AF b := by
  rw [Cohorts.retained k lt]
  ext i
  rw [mem_inter,mem_sdiff,mem_sdiff]
  by_cases z : i ∈ Cohorts.released k g
  · obtain ⟨t,r,w,e⟩ := (mem_filter.mp z).2
    simp only [entered,mem_filter]
    by_cases y : p i = .dark
    · simp [Assignment.common,openOwners,entered,z,y,movedOff (g:=g) (b:=7) i y,e,Status.live]
    simp [Assignment.common,openOwners,entered,z,y,e,Status.live]
  simp [z]

#print axioms ageTotal
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p


def five (N a h y l : ℕ) : List Assignment.Block :=
  [⟨h,4/2048,1⟩,⟨a-h,2/2048,1⟩,⟨l,4/2048,0⟩,⟨y-l,2/2048,0⟩,⟨N-a-y,1/2048,0⟩]

section
variable {T : Type} [DecidableEq T]
def priceOf (A H Y L : Finset T) (i : T) : ℚ :=
  if i ∈ H ∨ i ∈ L then 4/2048 else if i ∈ A ∨ i ∈ Y then 2/2048 else 1/2048

theorem pieces {W : T → ℚ} {Z : T → ℕ} {A V : Finset T} {cs : List Assignment.Block}
    {k : ℚ} {z : ℕ} (sub : A ⊆ V)
    (wk : ∀ i ∈ A,W i = k) (zh : ∀ i ∈ A,Z i = z)
    (t : Assignment.Partition W Z (V \ A) cs) :
    Assignment.Partition W Z V (⟨A.card,k,z⟩::cs) := by
  have g := Assignment.Partition.step disjoint_sdiff_self_right wk zh t
  rwa [union_sdiff_of_subset sub] at g

theorem fivePartition [Fintype T] {A F Y L : Finset T} {Z : T → ℕ}
    (fa : F ⊆ A) (ya : Y ⊆ univ \ A) (ly : L ⊆ Y)
    (z : ∀ i,Z i = if i ∈ A then 1 else 0) :
    Assignment.Partition (priceOf A F Y L) Z univ
      (five (Fintype.card T) A.card F.card Y.card L.card) := by
  have V : (univ \ F) \ (A \ F) = univ \ A := by ext i;have : i ∈ F → i ∈ A := fun h => fa h;simp;tauto
  have U : ((univ \ A) \ L) \ (Y \ L) = (univ \ A) \ Y := by
    ext i
    have : i ∈ L → i ∈ Y := fun h => ly h
    simp
    tauto
  unfold five
  rw [←card_sdiff_of_subset fa,←card_sdiff_of_subset ly,←card_univ,
    ←card_sdiff_of_subset (subset_univ A),←card_sdiff_of_subset ya]
  refine pieces (subset_univ F) (fun i hi => by simp [priceOf,hi])
    (fun i hi => by simp [z,fa hi]) ?_
  refine pieces (sdiff_subset_sdiff (subset_univ A) Subset.rfl) ?_ ?_ ?_
  · intro i hi
    obtain ⟨iA,iF⟩ := mem_sdiff.mp hi
    have nL : i ∉ L := fun x => (mem_sdiff.mp (ya (ly x))).2 iA
    simp [priceOf,iA,iF,nL]
  · intro i hi
    simp [z,(mem_sdiff.mp hi).1]
  rw [V]
  refine pieces (ly.trans ya) (fun i hi => by simp [priceOf,hi])
    (fun i hi => by simp [z,(mem_sdiff.mp (ya (ly hi))).2]) ?_
  refine pieces (sdiff_subset_sdiff ya Subset.rfl) ?_ ?_ ?_
  · intro i hi
    obtain ⟨iY,iL⟩ := mem_sdiff.mp hi
    have nF : i ∉ F := fun x => (mem_sdiff.mp (ya iY)).2 (fa x)
    simp [priceOf,iY,iL,nF]
  · intro i hi
    simp [z,(mem_sdiff.mp (ya (mem_sdiff.mp hi).1)).2]
  rw [U]
  refine pieces Subset.rfl ?_ ?_ ?_
  · intro i hi
    obtain ⟨v,iY⟩ := mem_sdiff.mp hi
    have iA := (mem_sdiff.mp v).2
    have iF : i ∉ F := fun x => iA (fa x)
    have iL : i ∉ L := fun x => iY (ly x)
    simp [priceOf,iA,iY,iF,iL]
  · intro i hi
    simp [z,(mem_sdiff.mp (mem_sdiff.mp hi).1).2]
  rw [sdiff_self]
  exact Assignment.Partition.empty
end
#print axioms fivePartition
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p



def subsetOf (Y : Finset H) : Finset ↥CO := univ.filter fun i => i.val ∈ Y
def freshSix (g : H → Status) := subsetOf (p:=p) (b:=b) (Cohorts.released 6 g)
def flaggedSix (g : H → Status) := subsetOf (p:=p) (b:=b) (Cohorts.marked 6 g)
def old (d : Fin 4) (g : H → Status) :=
  if d.val ≤ 1 then Cohorts.released 5 g ∪ Cohorts.released 4 g else Cohorts.released 5 g
def flagged (d : Fin 4) (g : H → Status) :=
  if d.val ≤ 1 then Cohorts.marked 5 g ∪ Cohorts.marked 4 g else Cohorts.marked 5 g
theorem markedSub (d : Fin 4) (g : H → Status) : flagged d g ⊆ old d g := by
  unfold flagged old
  split <;> first | exact submarked _ _ | exact union_subset_union (submarked _ _) (submarked _ _)
theorem distinct {j : H} {a b : ℕ} (ha : j ∈ Cohorts.released a g)
    (hb : j ∈ Cohorts.released b g) (ab : a ≠ b) : False := by
  obtain ⟨i,l,t,v⟩ := (mem_filter.mp ha).2
  obtain ⟨j,m,u,w⟩ := (mem_filter.mp hb).2
  exact ab (Status.released.inj (v.symm.trans w)).1
local notation "X" => freshSix (p:=p) (b:=b) g
local notation "F" => flaggedSix (p:=p) (b:=b) g
local notation "L" => subsetOf (p:=p) (b:=b) (old d g)
local notation "M" => subsetOf (p:=p) (b:=b) (flagged d g)
theorem promotions (h : Clear g (Choice.plain ∘ p) b) (ok : Well 7 g)
    {y l : ℕ} (yo : (L).card ≤ y) (lo : (M).card ≤ l)
    (yl : l ≤ y) (cap : y ≤ (CO).card - (X).card) :
    ∃ quote : Prices h d,quote.cs = five (CO).card (X).card (F).card y l := by
  have a : (F) ⊆ X := fun _ hi => mem_filter.mpr
    ⟨mem_univ _,submarked g 6 (mem_filter.mp hi).2⟩
  have b0 : (L) ⊆ univ \ X := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,fun x => ?_⟩
    have p6 := (mem_filter.mp x).2
    have hy := (mem_filter.mp hi).2
    unfold old at hy
    split at hy
    · rcases mem_union.mp hy with h5|h4
      · exact distinct h5 p6 (by decide)
      exact distinct h4 p6 (by decide)
    exact distinct hy p6 (by decide)
  have c : (M) ⊆ L := fun _ hi => mem_filter.mpr
    ⟨mem_univ _,markedSub d g (mem_filter.mp hi).2⟩
  obtain ⟨Y,ly,ys,yn⟩ := exists_subsuperset_card_eq b0 yo (by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe];exact cap)
  obtain ⟨Z,lz,zs,zn⟩ := exists_subsuperset_card_eq (c.trans ly) lo (by omega)
  have z : ∀ i,aged g (Choice.plain ∘ p) b (pool h i) = if i ∈ X then 1 else 0 := by
    intro i
    simp [freshSix,subsetOf,ageInside h ok]
  refine ⟨⟨priceOf X F Y Z,?_,_,fivePartition a ys zs z⟩,by simp only [yn,zn,Fintype.card_coe]⟩
  intro i
  have z0 := ok.ready i.val
  unfold charge
  cases e : g i.val with
  | centered | pending => unfold priceOf;split_ifs <;> norm_num [unitsAt]
  | released t idx r m =>
    rw [e] at z0
    have ht : t < 7 := z0.1
    by_cases v : poolBase d ≤ t
    · have rate : i ∈ X ∨ i ∈ Y := by
        by_cases u : t = 6
        · subst t; exact Or.inl (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,idx,r,m,e⟩⟩)
        right
        apply ly
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        unfold old
        unfold poolBase at v
        split_ifs at v ⊢ <;> first
          | exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,idx,r,m,by rwa [show t=5 by omega] at e⟩)
          | exact mem_filter.mpr ⟨mem_univ _,idx,r,m,by rwa [show t=5 by omega] at e⟩
          | (rcases (show t=4 ∨ t=5 by omega) with rfl|rfl <;>
            first | exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,idx,r,m,e⟩) |
              exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,idx,r,m,e⟩))
      have not4 : ¬(r=4 ∧ m=true) := by
        rintro ⟨rfl,rfl⟩
        have := ok.plain _ _ _ _ e
        omega
      unfold priceOf
      rw [unitsAt,if_pos v,if_neg not4,if_pos rate]
      by_cases s : r=2 ∧ m=true
      · obtain ⟨rfl,rfl⟩ := s
        have flag : i ∈ F ∨ i ∈ Z := by
          by_cases u : t = 6
          · subst t;exact Or.inl (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,idx,e⟩⟩)
          right
          apply lz
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          unfold flagged
          unfold poolBase at v
          split_ifs at v ⊢
          · rcases (show t=4 ∨ t=5 by omega) with rfl|rfl
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,idx,e⟩)
            exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,idx,e⟩)
          rw [show t=5 by omega] at e
          exact mem_filter.mpr ⟨mem_univ _,idx,e⟩
        rw [if_pos flag]
        norm_num
      rw [if_neg s]
      split <;> norm_num
    rw [unitsAt,if_neg v]
    unfold priceOf
    split_ifs <;> norm_num
#print axioms promotions
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p



local notation "X" => freshSix (p:=p) (b:=b) g
local notation "F" => flaggedSix (p:=p) (b:=b) g
local notation "L" => subsetOf (p:=p) (b:=b) (old d g)
local notation "M" => subsetOf (p:=p) (b:=b) (flagged d g)

theorem restrictedMark {k : ℕ} (lt : k<7) :
    Cohorts.marked k g ∩ CO = Cohorts.marked k AF \ entered AF b := by
  rw [Cohorts.markStays g p lt]
  ext i
  rw [mem_inter,mem_sdiff,mem_sdiff]
  by_cases z : i ∈ Cohorts.marked k g
  · obtain ⟨t,e⟩ := (mem_filter.mp z).2
    simp only [entered,mem_filter]
    by_cases y : p i = .dark
    · simp [Assignment.common,openOwners,z,y,movedOff (g:=g) (b:=7) i y,e,Status.live]
    simp [Assignment.common,openOwners,z,y,e,Status.live]
  simp [z]

theorem sixExact :
    (X).card = (detail 8 AF).base.two - Cohorts.late 8 AF b ∧
    (F).card = (detail 8 AF).two - Cohorts.hits 8 AF b := by
  unfold freshSix flaggedSix subsetOf
  rw [restrictedCard,restrictedCard,restrictedRelease (by decide : 6<7),
    restrictedMark (by decide : 6<7),card_sdiff,card_sdiff]
  constructor <;> rfl

def oldBound (d : Fin 4) (five four : ℕ) := if d.val ≤ 1 then five + four else five

theorem oldUpper :
    (L).card ≤ oldBound d (detail 8 AF).base.three (detail 7 g).base.three ∧
    (M).card ≤ oldBound d (detail 8 AF).three (detail 7 g).three := by
  have v : (Cohorts.released 5 g ∩ CO).card ≤ (detail 8 AF).base.three := by
    rw [restrictedRelease (by decide : 5<7)]
    exact card_le_card sdiff_subset
  have w : (Cohorts.marked 5 g ∩ CO).card ≤ (detail 8 AF).three := by
    rw [restrictedMark (by decide : 5<7)]
    exact card_le_card sdiff_subset
  unfold subsetOf old flagged oldBound
  rw [restrictedCard,restrictedCard]
  split
  · rw [union_inter_distrib_right,union_inter_distrib_right]
    exact ⟨(card_union_le _ _).trans (Nat.add_le_add v (card_le_card inter_subset_left)),
      (card_union_le _ _).trans (Nat.add_le_add w (card_le_card inter_subset_left))⟩
  exact ⟨v,w⟩

#print axioms sixExact
#print axioms oldUpper
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p



local notation "X" => freshSix (p:=p) (b:=b) g
local notation "F" => flaggedSix (p:=p) (b:=b) g
local notation "L" => subsetOf (p:=p) (b:=b) (old d g)
local notation "M" => subsetOf (p:=p) (b:=b) (flagged d g)


def terminal (q : ℕ) (d : Fin 4) (seven eight : Marked)
    (sent act live late hit : ℕ) : Cell :=
  let count := seven.base.lit + sent
  let C := q - (count + act)
  let R := count - eight.base.lit
  let a := eight.base.two - late
  let f := eight.two - hit
  let y := min (C - a) (oldBound d eight.base.three seven.base.three)
  let l := min y (oldBound d eight.three seven.three)
  let ctx : Context := ⟨q,C,R,q-live,q-live-C+a,live,2,five C a f y l⟩
  let on := eight.base.lit+act
  ⟨ctx,if on ≤ 5 then on else min q (blockLimit on),count*(2^(d.val+1)-2),
   fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2)⟩

theorem firstPaid (hr : p ∈ Wide.available u 7 g) (d : Fin 4) :
    (∑ j,withheld d ((Choice.plain ∘ p) j)) =
      ((Cohorts.live g).card + Bands.activations g p) * (2^(d.val+1)-2) := by
  rw [←onCard hr]
  trans ∑ _j ∈ univ.filter (fun j => p j ≠ .dark), (2^(d.val+1)-2 : ℕ)
  · rw [sum_filter]
    refine sum_congr rfl ?_
    intro i _
    by_cases k : p i = .dark
    · simp [k,withheld]
    simp only [Function.comp_apply,withheld,if_pos k]
  simp

theorem duePaid (q : ℕ) (p : H → Run) (i : Fin 4) :
    laterDue q (Ordinary2754.cap q) i (Choice.plain ∘ p) =
      Wide.demand q (Ordinary2754.cap q) 28 i 8 - Fintype.card H * (2^(i.val+1)-2) := by
  have no : mutedSet (Choice.plain ∘ p) = ∅ := by
    ext j
    simp [mutedSet,Choice.run]
  rw [laterDue,no,card_empty,zero_mul,Nat.sub_zero]

theorem toTerminal (ok : Well 7 g) (hr : p ∈ Wide.available u 7 g)
    (hb : b ∈ Wide.available u 8 AF)
    (pay : 0 < ∏ x,Wide.fee u 8 (AF x) (b x)) :
    ∃ P : Prices (clearLast (r:=Choice.plain ∘ p) hb) d,
      physical P (Fintype.card H) 2 =
       terminal (Fintype.card H) d (detail 7 g) (detail 8 AF)
        (Bands.activations g p) (Bands.activations AF b)
        (Cohorts.live (Cohorts.moved 8 AF b)).card (Cohorts.late 8 AF b) (Cohorts.hits 8 AF b) := by
  let z := clearLast (r:=Choice.plain ∘ p) hb
  let y := min ((CO).card - (X).card) (oldBound d (detail 8 AF).base.three (detail 7 g).base.three)
  let l := min y (oldBound d (detail 8 AF).three (detail 7 g).three)
  have ly : (L).card ≤ y := by
    refine le_min ?_ (oldUpper (p:=p) (b:=b) (d:=d) (g:=g)).1
    have sub : (L) ⊆ univ \ X := by
      intro i hi
      refine mem_sdiff.mpr ⟨mem_univ _,fun x => ?_⟩
      have p6 := (mem_filter.mp x).2
      have hy := (mem_filter.mp hi).2
      unfold old at hy
      split at hy
      · rcases mem_union.mp hy with h5|h4
        · exact distinct h5 p6 (by decide)
        exact distinct h4 p6 (by decide)
      exact distinct hy p6 (by decide)
    simpa only [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe] using card_le_card sub
  have ml : (M).card ≤ l := by
    refine le_min ((card_le_card ?_).trans ly) (oldUpper (p:=p) (b:=b) (d:=d) (g:=g)).2
    exact fun _ hi => mem_filter.mpr ⟨mem_univ _,markedSub d g (mem_filter.mp hi).2⟩
  obtain ⟨P,hP⟩ := promotions z ok ly ml (min_le_left ..) (min_le_left ..)
  refine ⟨P,?_⟩
  obtain ⟨e1,e2,e3⟩ := counts ok hr hb pay
  obtain ⟨s1,s2⟩ := sixExact (g:=g) (b:=b) (p:=p)
  have a := ageTotal z ok
  change _ = _ + (X).card at a
  unfold physical Prices.ctx context fineLimit rosterLimit
  dsimp only
  rw [hP,firstPaid hr,darkCount,lastCount,a]
  unfold l y
  rw [s1,s2,e1,e2,e3]
  simp only [duePaid]
  rfl

#print axioms toTerminal
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}

def directWord (q : ℕ) (d : Fin 4) : WordPrice :=
  fun seven m k a t h tag v c n u r =>
   (terminal q d seven (seven.step k a t h tag) a n c u r).bill q d m v (program q d)

def candidate : Band → Tables := fun _ _ q d => directWord q d

theorem validated [Fact _root_.Uniform2754.WarmReplay] : Bands.Cohorts.ChainRim.Direct guide candidate := by
  intro j hj i n lo hi d a g well m hm r hr tr act z hz endA pay tagOk
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  obtain ⟨P,hP⟩ := toTerminal (d:=d) well hr hz pay
  rw [Fintype.card_fin] at hP
  refine tariffsFromRun P hu well.ready (by simpa using hi) (w:=2)
    (fun _ hx => directSlot well hr hz hx hu) ?_
  change Check n d m (program n d) (fun v =>
     Bands.Cohorts.profile z (Cohorts.moved 7 g r)
       (Bands.Cohorts.lookup g r m (candidate j i n d) v)) (physical P n 2)
  rw [hP,nextMarks well hr 7 rfl m tr.ne']
  exact fun _ => le_max_right ..

#print axioms validated
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
