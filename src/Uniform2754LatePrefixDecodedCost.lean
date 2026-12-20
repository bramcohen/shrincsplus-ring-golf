import Uniform2754LatePrefixLanes
import Uniform2754LatePrefixDiscountOff
import Uniform2754LatePrefixRebate

/-! The decoded cost waives the largest fee in each block. The
transition only waives one eligible fee, which suffices for an upper bound. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

open Batch Return.OrbitBill

theorem pat_bound (P : Pat n) (D : Finset (Fin n))
    (ok : ∀ i ∈ D, i ∈ P.R ∧ (P.d i).natAbs ≠ 1)
    (inj : Set.InjOn (fun i => (P.r i-1)/4) ↑D) :
    P.cost ≤ ∏ i ∈ P.R \ D, (priorFee (P.d i) : ℚ) := by
  refine rebate_bound P.R D (extraBlocks P.R P.r P.d) (fun i => (P.r i-1)/4)
    (fun i => (priorFee (P.d i) : ℚ)) (blockFee P.R P.r P.d)
    (fun i hi => (ok i hi).1) (fun i _ => Nat.cast_nonneg _) ?_ ?_ inj ?_
  · intro b _
    unfold blockFee
    split <;> norm_num
  · intro i hi
    exact mem_image.mpr ⟨i,mem_filter.mpr (ok i hi),rfl⟩
  · intro i hi
    obtain ⟨mem,extra⟩ := ok i hi
    unfold priorFee blockFee
    rw [if_neg extra]
    by_cases e : (P.d i).natAbs = 2
    · rw [if_pos e]; split <;> norm_num
    · rw [if_neg e,if_pos ⟨i,mem,extra,rfl,e⟩]; norm_num

theorem decoded_cost (h : Legal k x y tr) {D : Finset (Fin n)}
    (disc : Discounts k x y tr (j+1) D) :
    (decode k x y tr).cost ≤ ∏ i, (owed k x y tr (j+1) D i : ℚ) := by
  let P := decode k x y tr
  have ok (i : Fin n) (hi : i ∈ D) : i ∈ P.R ∧ (P.d i).natAbs ≠ 1 := by
    obtain ⟨u,_,_,_,big,eq,off⟩ := disc.dates i hi
    have m : i ∈ P.R := decoded_R.mpr ⟨off,by rw [eq]; omega⟩
    refine ⟨m,?_⟩
    have de : P.d i = _ := (decoded_lane h m).2.1
    rw [de,signed_abs,eq]
    omega
  have inj : Set.InjOn (fun i => (P.r i-1)/4) ↑D := by
    intro i hi l hl eq
    have time (u : Fin n) (m : u ∈ D) : P.r u = _ := (decoded_lane h (ok u m).1).1
    dsimp only at eq
    rw [time i hi,time l hl] at eq
    exact disc.distinct hi hl eq
  refine le_trans (pat_bound P D ok inj) (le_of_eq ?_)
  rw [←prod_subset (subset_univ (P.R \ D)) (f:=fun i => (owed k x y tr (j+1) D i : ℚ)) ?_]
  · apply prod_congr rfl
    intro i hi
    obtain ⟨m,no⟩ := mem_sdiff.mp hi
    obtain ⟨off,pos⟩ := decoded_R.mp m
    have de : P.d i = _ := (decoded_lane h m).2.1
    simp only [owed,busy,waiting_done,union_empty,off,pos.ne',no,or_self,if_false,de,priorFee,signed_abs]
  · intro i _ miss
    by_cases hit : i ∈ active k x y tr (j+1)
    · simp [owed,busy,hit]
    by_cases z : observed k x y tr (j+1) i = 0
    · simp [owed,z]
    have m : i ∈ P.R := decoded_R.mpr ⟨hit,Nat.pos_of_ne_zero z⟩
    have yes : i ∈ D := Classical.byContradiction fun no => miss (mem_sdiff.mpr ⟨m,no⟩)
    simp [owed,yes]

#print axioms decoded_cost
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
