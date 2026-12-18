import Uniform2754ChainRepairGapWholeCost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}

abbrev Half := ℚ × ℚ

def price (g : Status) (u b : ℕ) : Half :=
  (sideRate g u b (some false),sideRate g u b (some true))

def visit (p : Half) (F : ℕ → ℕ → ℚ) (a l : ℕ) :=
  F a l + p.1 * F (a+1) l + p.2 * F a (l+1)

def schedule : List Half → (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ)
  | [],F => F
  | p::ps,F => schedule ps (visit p F)

def separate (n : ℕ) : Pick (Fin (n+1)) ≃ Option Bool × Pick (Fin n) where
  toFun g := (g 0,fun i => g i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by funext i;cases i using Fin.cases <;> simp
  right_inv p := by simp

theorem headLoad (d : Option Bool) (p : Pick (Fin n)) (b : Bool) :
    load (Fin.cons d p : Pick (Fin (n+1))) b = load p b + (if d=some b then 1 else 0) := by
  have eq {m : ℕ} (a : Pick (Fin m)) :
      load a b = ∑ i, if a i=some b then 1 else (0:ℕ) := by simp [load]
  rw [eq,eq,Fin.sum_univ_succ,add_comm]
  simp

def plan (g : Fin n → Status) (u b : ℕ) := List.ofFn fun i => price (g i) u b

theorem objective (g : Fin n → Status) (u b : ℕ) (F : ℕ → ℕ → ℚ) :
    (∑ p : Pick (Fin n), weight g u b p * F (load p false) (load p true)) =
      schedule (plan g u b) F 0 0 := by
  induction n generalizing F with
  | zero => simp [weight,load,plan,schedule]
  | succ n ih =>
    have hw (d : Option Bool) (p : Pick (Fin n)) :
        weight g u b (Fin.cons d p) =
          sideRate (g 0) u b d * weight (fun i => g i.succ) u b p := by
      simp [weight,Fin.prod_univ_succ]
    have step : plan g u b = price (g 0) u b :: plan (fun i : Fin n => g i.succ) u b := by
      simp [plan,List.ofFn_succ]
    rw [step,schedule,←ih,←Equiv.sum_comp (separate n).symm,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro p _
    rw [Fintype.sum_option,Fintype.sum_bool]
    simp only [separate,Equiv.coe_fn_symm_mk,hw,headLoad,visit,price]
    by_cases z : (g 0).live = true <;> simp [sideRate,z] <;> ring

theorem commute (p q : Half) (F : ℕ → ℕ → ℚ) : visit p (visit q F) = visit q (visit p F) := by
  funext a l
  unfold visit
  ring

theorem reorder {xs ys : List Half} (m : xs.Perm ys) (F : ℕ → ℕ → ℚ) :
    schedule xs F = schedule ys F := by
  induction m generalizing F with
  | nil => rfl
  | cons p _ ih => simp only [schedule,ih]
  | swap p q rest => simp only [schedule,commute p q]
  | trans _ _ ih jh => exact (ih F).trans (jh F)

def mass (xs : List Half) (a l : ℕ) :=
  schedule xs (fun i j => if i=a ∧ j=l then 1 else 0) 0 0

theorem emitMass (g : Fin n → Status) (u b a l : ℕ) :
    mass (plan g u b) a l =
      ∑ p : Pick (Fin n), if load p false = a ∧ load p true = l then weight g u b p else 0 := by
  rw [mass,←objective]
  simp [mul_ite]

theorem massPos (g : Fin n → Status) (u b a l : ℕ) :
    0 ≤ mass (plan g u b) a l := by
  rw [emitMass]
  apply sum_nonneg
  intro p _
  split
  · exact prod_nonneg fun i _ => rateNonneg _ _ _ _
  · exact le_rfl

theorem activationTable (g : Fin n → Status) (u b : ℕ) (F : (Bool → ℕ) → ℚ) :
    (∑ p : Pick (Fin n), weight g u b p * F (load p)) =
    ∑ a ∈ range (n+1), ∑ l ∈ range (n+1),
      mass (plan g u b) a l * F (fun d => if d then l else a) := by
  simp only [emitMass,sum_mul]
  rw [show (∑ a ∈ range (n+1), ∑ l ∈ range (n+1), ∑ p : Pick (Fin n),
      (if load p false=a ∧ load p true=l then weight g u b p else 0) *
      F (fun d => if d then l else a)) = _ from
    sum_congr rfl (fun _ _ => sum_comm)]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have small (d) : load p d ∈ range (n+1) := by
    rw [mem_range]
    exact Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
  rw [sum_eq_single_of_mem (load p false) (small false)]
  · rw [sum_eq_single_of_mem (load p true) (small true)]
    · have e : (fun d : Bool => if d then load p true else load p false) = load p := by
        funext d;cases d <;> rfl
      rw [e,if_pos ⟨rfl,rfl⟩]
    · intro i _ ne
      rw [if_neg (fun a => ne a.2.symm),zero_mul]
  · intro i _ ne
    apply sum_eq_zero
    intro l _
    rw [if_neg (fun a => ne a.1.symm),zero_mul]

#print axioms activationTable
#print axioms reorder
#print axioms objective
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
