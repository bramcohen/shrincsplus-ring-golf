import Uniform2754ChainRimStarts
import Uniform2754ChainRimWarmBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated

variable (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (A B : Chart) (y : Named D A.D B.D r b) (u : ℕ) (g : H → Status) (j : H)



def unspentFee (a : ℕ) : Cost := (1,(a : ℚ)/2048)

theorem allQuiet (s : Status) (ns : s.live ≠ true) :
    basicWeight s 1 true ≤ (8:ℚ)/2048 := by
  simp only [basicWeight,if_true,Flex.assigned,if_neg ns,one_mul,density]
  cases s <;> simp only [endUnits] <;> (try split) <;> norm_num

theorem vacant (off : j ∉ firstOwners r b y)
    (e : j ∉ univ.image (Assignment.front r b y).2) (l : j ∉ univ.image (back r b y))
    (a k : ℕ) (ha : a ≤ 8) (hk : k ≤ 256)
    (cap : basicWeight (status g r b j) 1 true ≤ (a:ℚ)/2048) :
    quoted k (unitFee d root score A B y u g j) (1,unspentFee a) := by
  by_cases h : (picks A B).Nonempty
  · have low := (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Partial.Warm.discount _ true).trans cap
    simp only [quoted,unclaimed d root score A B y u g j off e l h,unspentFee,one_mul]
    refine ⟨zero_le_one,_root_.Short2755.Primary.RootGame.Alias29.Reentry.Partial.Warm.assignedNN _ zero_le_one,zero_le_one,le_rfl,?_,low⟩
    have bound : (a:ℚ) ≤ 8 := by exact_mod_cast ha
    have bound' : (k:ℚ) ≤ 256 := by exact_mod_cast hk
    have n : 0 ≤ _root_.Short2755.Primary.RootGame.Alias29.Reentry.Partial.Warm.basicWeight (status g r b j) 1 true := _root_.Short2755.Primary.RootGame.Alias29.Reentry.Partial.Warm.assignedNN _ zero_le_one
    refine (mul_le_mul_of_nonneg_right bound' n).trans ?_
    linarith
  simp only [quoted,empty _ _ _ _ _ _ _ _ h,unspentFee,one_mul,mul_zero]
  exact ⟨le_rfl,le_rfl,zero_le_one,zero_le_one,zero_le_one,by positivity⟩

theorem scheduled (q n d e r i : ℕ) (hq : q ≤ 28) : schedule q n d e r i ≤ 256 := by
  unfold schedule
  split_ifs <;> omega

theorem unused (off : j ∉ firstOwners r b y)
    (e : j ∉ univ.image (Assignment.front r b y).2) (l : j ∉ univ.image (back r b y))
    (k : ℕ) (hk : k ≤ 256) (dark : ¬ BatchData.active g r b j) :
    quoted k (unitFee d root score A B y u g j) (1,unspentFee 8) :=
  vacant d root score A B y u g j off e l 8 k le_rfl hk (allQuiet _ dark)

theorem untreated (off : j ∉ firstOwners r b y)
    (e : j ∉ univ.image (Assignment.front r b y).2) (l : j ∉ univ.image (back r b y))
    (k : ℕ) (hk : k ≤ 256) (dark : ¬ BatchData.active g r b j)
    (h : Bands.Well 7 g) (mem : j ∈ Assignment.common r b) :
    quoted k (unitFee d root score A B y u g j) (1,unspentFee (oldUnits (g j))) := by
  refine vacant d root score A B y u g j off e l _ k ?_ hk (idle h mem dark)
  cases g j <;> simp only [oldUnits] <;> (try split) <;> omega

#print axioms unused
#print axioms untreated
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
