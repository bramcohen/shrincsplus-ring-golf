import TraceCover
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

attribute [local irreducible] edge taps echo lowPos pos Rank.endpoint trace profile event wire
attribute [local instance] records
attribute [local irreducible] Track.token Track.source Track.describe
variable {x : Phys}

def atomCost (r : Record x) (v : Path) : ℚ := if token x v = r then 1 else 0
def law (r : Record x) : ℚ := umean Path (atomCost r)

theorem atomNN (r : Record x) (v : Path) : 0 ≤ atomCost r v := by
  unfold atomCost
  split <;> norm_num
theorem lawNN (r : Record x) : 0 ≤ law r := umean_nonneg (atomNN r)
theorem lawLe (r : Record x) : law r ≤ (event x r.val).price := by
  apply le_trans _ (Joint.single _)
  apply umean_mono
  intro v
  unfold atomCost
  split
  · rename_i h
    subst r
    have e := markedEvent x v
    rw [ind,token,if_pos e]
  · exact indNN _ _

theorem normalized (x : Phys) : ∑ r : Record x, law r = 1 := by
  unfold law
  rw [←umean_sum]
  have e (v : Path) : ∑ r : Record x, atomCost r v = 1 := by
    rw [sum_eq_single (token x v)]
    · exact if_pos rfl
    · intro r _ ne
      exact if_neg (Ne.symm ne)
    · simp
  simp_rw [e,umean_const]

variable (i : Fin 31) (x : Phys)

theorem atomProduct (w : Witness i x) (B : Fin (load i) → Path) :
    (∏ j, atomCost (w j) (B j)) = if describe i x B = w then 1 else 0 := by
  split
  · rename_i h
    subst w
    apply prod_eq_one
    intro j _
    rw [atomCost,describe,if_pos rfl]
  · rename_i h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ j)
    rw [describe] at hj
    exact if_neg hj

theorem pushforward (g : Witness i x → ℚ) :
    umean (Fin (load i) → Path) (fun B => g (describe i x B)) =
    ∑ w : Witness i x, g w * ∏ j, law (w j) := by
  have e (B : Fin (load i) → Path) :
      g (describe i x B) = ∑ w : Witness i x, g w * ∏ j, atomCost (w j) (B j) := by
    simp_rw [atomProduct]
    rw [sum_eq_single (describe i x B)]
    · rw [if_pos rfl,mul_one]
    · intro w _ h
      rw [if_neg (Ne.symm h),mul_zero]
    · simp
  simp_rw [e]
  rw [umean_sum]
  apply sum_congr rfl
  intro w _
  rw [umean_mul_left,Rank.product (fun j v => atomCost (w j) v)]
  rfl

variable (last : ℕ → Curve)
def exactBill := ∑ w : Witness i x, price i x last w * ∏ j, law (w j)
theorem exactAverage (hi : layer i = 0) :
    umean (Fin (load i) → Path) (value i x last) ≤ exactBill i x last := by
  unfold exactBill
  rw [←pushforward]
  apply umean_mono
  intro B
  rw [realized i x last hi B]
  exact le_max_right _ _
theorem cheaper : exactBill i x last ≤ bill i x last := by
  unfold exactBill bill
  apply sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
  exact prod_le_prod (fun _ _ => lawNN _) (fun _ _ => lawLe _)
#print axioms normalized
#print axioms exactAverage
#print axioms cheaper
end
end Short2755.Primary.Trio.Track
