import Uniform2754OutsideTripleInteriorGroupMix
import Uniform2754OutsideTripleInteriorTrafficLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Tensor Function Window Schedule
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
variable {n j c l : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ} {E : Finset Token}
variable {A : Finset (Fin n)} {L : History n}
variable {T : List ℕ} (D : Traffic n)

private theorem fresh (ok : Available A L)
    {i : Fin n} (hi : i ∈ A) : ∀ z ∈ L, z.2 ≠ i := by
  induction ok with
  | start => simp
  | add _ _ _ ih =>
    intro z h
    rcases List.mem_cons.mp h with rfl|l
    · exact (mem_erase.mp hi).1.symm
    exact ih (mem_erase.mp hi).2 _ l

theorem groupPivot (supported : D.Supported k r W) (tight : D.Tight j T)
    (hj : j≤27) (good : Cluster j c l E) (ok : Available A L) {i : Fin n} (hi : i∈A) :
    (∑ e∈E, mass W (realizes k j r ((e,i)::L))) ≤
      unit (D.toSchedule.span (j+c) i) (duration j c) * mass W (realizes k j r L) := by
  unfold mass
  rw [sum_comm]
  simp_rw [Schedule.groupSum good]
  apply pivot_bound _ _ i
  intro a
  have stable (x : Ticket) : realizes k j r L (update a i x) ↔ realizes k j r L a := by
    unfold realizes
    exact forall_congr' fun z => forall_congr' fun hz => by rw [update_of_ne (fresh ok hi z hz)]
  by_cases h : realizes k j r L a
  · simpa only [update_self,stable,h,and_true,if_true] using D.clusterLocal supported tight hj good i a
  simp only [stable,h,and_false,if_false,sum_const_zero,mul_zero,le_refl]

theorem clusterRow (supported : D.Supported k r W) (tight : D.Tight j T)
    (hj : j≤27) (good : Cluster j c l E) (ok : Available A L) :
    (∑ e∈E,∑ i∈A, mass W (realizes k j r ((e,i)::L))) ≤
      rate n j L.length (c,0) * mass W (realizes k j r L) := by
  rw [sum_comm]
  apply le_trans (sum_le_sum fun i hi => D.groupPivot supported tight hj good ok hi)
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ => ite_nonneg (supported.nn a) le_rfl)
  let v := duration j c
  have lv : 7 ≤ v := by unfold v duration;omega
  have hv : v ≤ 11 := by unfold v duration;omega
  have small : unit 11 v ≤ unit 9 v := by interval_cases v <;> norm_num [unit]
  have med : unit 11 v ≤ unit 10 v := by interval_cases v <;> norm_num [unit]
  have bound := tierSum (S:=A) (D.toSchedule.scarce (j+c) 9) (D.toSchedule.scarce (j+c) 10) small med
  rw [left n ok] at bound
  refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
  intro i _
  unfold spanRate span v
  split_ifs <;> rfl

theorem withGuard (supported : D.Supported k r W) :
    D.Supported k r (fun a => W a * taken k r a) where
  nn a := mul_nonneg (supported.nn a) (indNN _)
  seen a h := supported.seen a (mul_ne_zero_iff.mp h).1
  stable a i x y eq site vis cen := by
    have d : tag k x = tag k y := Prod.ext site (congrArg (fun z => z.2.1) eq)
    have same : tag k ∘ update a i x = tag k ∘ update a i y := by
      funext l
      by_cases h : l = i
      · subst l; simp only [comp_apply,update_self,d]
      simp only [comp_apply,update_of_ne h]
    unfold taken
    rw [same,supported.stable a i x y eq site vis cen]

theorem scheduledGroups {T : List ℕ} (ρ : ℚ) (hr : 0 ≤ ρ) (supported : D.Supported k r W)
    (tight : D.Tight j T) (B : Narrow.GroupTable n j)
    (cap : ∀ L : List (Mark n), (∀ m∈L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T, t < m.u) →
      mass (weightedCost k r W L) (fun a => deepAt j k n a r ∧ ∀ t∈T, repair t k n a r) ≤
        ρ * ∑ a, weightedCost k r W L a)
    (pre : ∀ t∈T,t<j) (hj : j≤27) (hn : n≤28) :
    mass W (fun a => rest j k n a r ∧ ∀ t∈T,repair t k n a r) ≤
      ρ * (B.price 0 0 0 * ∑ a,W a * taken k r a) := by
  let P : Narrow.GroupBudget k j r (fun a => W a * taken k r a) :=
    { C := fun L => mass (fun a => W a * taken k r a) (realizes k j r L)
      base := fun _ => le_rfl
      row := by
        intro A L ok c l E good
        exact D.clusterRow (D.withGuard supported) tight hj good ok }
  have h := groupMix ρ hr W supported.nn P B cap pre hj hn
  have nil : ∀ a : Bucket n, realizes k j r [] a := by simp [realizes]
  simpa only [P,mass,nil,if_true] using h

#print axioms scheduledGroups
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
