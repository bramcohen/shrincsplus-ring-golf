import Uniform2754OutsideTripleInteriorLocal
import Uniform2754OutsideTripleInteriorMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
variable {n j : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}
variable (S : Schedule n)

def rate (n j d : ℕ) (e : Token) : ℚ :=
  let v := duration j e.1
  ((n-d:ℕ):ℚ)*unit 11 v + (unit 9 v - unit 11 v) + (unit 10 v - unit 11 v)

theorem withGuard (supported : S.Supported k r W) :
    S.Supported k r (fun a => W a * taken k r a) where
  nn a := mul_nonneg (supported.nn a) (indNN _)
  seen a h := supported.seen a (mul_ne_zero_iff.mp h).1
  stable a i x y eq site vis := by
    have d : tag k x = tag k y := Prod.ext site (congrArg (fun z => z.2.1) eq)
    have same : tag k ∘ update a i x = tag k ∘ update a i y := by
      funext l
      by_cases h : l = i
      · subst l; simp only [comp_apply,update_self,d]
      simp only [comp_apply,update_of_ne h]
    unfold taken
    rw [same,supported.stable a i x y eq site vis]

def rowBudget (supported : S.Supported k r W) (pre : ∀ i, ∀ s∈S.times i, s < j)
    (hj : j ≤ 27) : InteriorBudget k j r W (rate n j) where
  C L := mass W (realizes k j r L)
  base _ := le_rfl
  row {A L} ok e mem := by
    let v := duration j e.1
    have lv : 7 ≤ v := by unfold v duration;omega
    have hv : v ≤ 11 := by unfold v duration;omega
    have small : unit 11 v ≤ unit 9 v := by interval_cases v <;> norm_num [unit]
    have med : unit 11 v ≤ unit 10 v := by interval_cases v <;> norm_num [unit]
    let x := spanRate (S.prior (j+e.1) 9) (S.prior (j+e.1) 10) (unit 9 v) (unit 10 v) (unit 11 v)
    have loc (i : Fin n) : Repair.Local k j r W i e (x i) := by
      have eq : x i = unit (S.span (j+e.1) i) v := by unfold x spanRate span;split_ifs <;> rfl
      rw [eq]
      exact S.deepLocal supported pre hj mem i
    apply le_trans (sum_le_sum fun i hi => localized ok hi (loc i))
    rw [←sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ => ite_nonneg (supported.nn a) le_rfl)
    have bound := tierSum (S:=A) (S.scarce (j+e.1) 9) (S.scarce (j+e.1) 10) small med
    rw [left n ok] at bound
    exact bound

theorem scheduled {T : List ℕ} (ρ : ℚ) (hr : 0 ≤ ρ) (supported : S.Supported k r W)
    (before : ∀ i, ∀ s∈S.times i,s < j) (D : InteriorTable n (rate n j))
    (cap : ∀ L : List (Mark n), (∀ m∈L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T, t < m.u) →
      mass (weightedCost k r W L) (fun a => deepAt j k n a r ∧ ∀ t∈T, repair t k n a r) ≤
        ρ * ∑ a, weightedCost k r W L a)
    (pre : ∀ t∈T,t<j) (hj : j≤27) (hn : n≤28) :
    mass W (fun a => rest j k n a r ∧ ∀ t∈T,repair t k n a r) ≤
      ρ * (D.price 0 0 0 * ∑ a,W a * taken k r a) := by
  have h := mixBillAt ρ hr W supported.nn (S.rowBudget (S.withGuard supported) before hj) D cap pre hj hn
  have nil : ∀ a : Bucket n, realizes k j r [] a := by simp [realizes]
  simpa only [rowBudget,mass,nil,if_true] using h

#print axioms rowBudget
#print axioms scheduled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
