import Uniform2754ChainRepairGapWholeCost
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


def Safe (xs : List Half) := ∀ p ∈ xs, 0 ≤ p
def Below (xs ys : List Half) :=
  ∀ F : ℕ → ℕ → ℚ, (∀ a l, 0 ≤ F a l) → ∀ a l, schedule xs F a l ≤ schedule ys F a l

theorem visitMono {p q : Half} (hp : 0 ≤ p) (h : p ≤ q)
    {F G : ℕ → ℕ → ℚ} (hF : ∀ a l, 0 ≤ F a l) (le : ∀ a l, F a l ≤ G a l)
    (a l : ℕ) : visit p F a l ≤ visit q G a l := by
  exact add_le_add (add_le_add (le _ _) (mul_le_mul h.1 (le _ _) (hF _ _) (hp.1.trans h.1)))
    (mul_le_mul h.2 (le _ _) (hF _ _) (hp.2.trans h.2))

theorem visitPos {p : Half} (hp : 0 ≤ p) {F : ℕ → ℕ → ℚ} (hF : ∀ a l, 0 ≤ F a l)
    (a l : ℕ) : 0 ≤ visit p F a l :=
  add_nonneg (add_nonneg (hF _ _) (mul_nonneg hp.1 (hF _ _))) (mul_nonneg hp.2 (hF _ _))

theorem runMono {xs : List Half} (s : Safe xs) {F G : ℕ → ℕ → ℚ}
    (hF : ∀ a l, 0 ≤ F a l) (le : ∀ a l, F a l ≤ G a l) :
    ∀ a l, schedule xs F a l ≤ schedule xs G a l := by
  induction xs generalizing F G with
  | nil => exact le
  | cons p ps ih =>
    have u := s p (by simp)
    exact ih (fun q h => s q (List.mem_cons_of_mem _ h)) (visitPos u hF) (visitMono u le_rfl hF le)

theorem push {p q : Half} {xs ys : List Half} (hp : 0 ≤ p) (h : p ≤ q)
    (s : Safe xs) (m : Below xs ys) : Below (p::xs) (q::ys) := by
  intro F hF a l
  exact (runMono s (visitPos hp hF) (visitMono hp h hF (fun _ _ => le_rfl)) a l).trans
    (m _ (visitPos (hp.trans h) hF) a l)

theorem exchange {xs ys zs : List Half} (p : xs.Perm ys) (h : Below ys zs) : Below xs zs := by
  intro F f a l
  rw [reorder p]
  exact h F f a l

theorem attach {xs ys rs ts : List Half} (s : Safe xs) (st : Safe ts)
    (h : Below xs ys) (k : Below rs ts) : Below (xs ++ rs) (ys ++ ts) := by
  have app (x y : List Half) (F) : schedule (x ++ y) F = schedule y (schedule x F) := by
    induction x generalizing F with
    | nil => rfl
    | cons _ _ ih => exact ih _
  have pos (x : List Half) (sx : Safe x) (F : ℕ → ℕ → ℚ) (hf : ∀ a l, 0 ≤ F a l) :
      ∀ a l, 0 ≤ schedule x F a l := by
    induction x generalizing F with
    | nil => exact hf
    | cons p ps ih =>
      exact ih (fun q h => sx q (List.mem_cons_of_mem _ h)) _ (visitPos (sx p (by simp)) hf)
  intro F f a l
  rw [app,app]
  have sw : (ys ++ ts).Perm (ts ++ ys) := List.perm_append_comm
  have swap : (xs ++ ts).Perm (ts ++ xs) := List.perm_append_comm
  exact (k _ (pos xs s F f) a l).trans (by
    rw [←app,←app,reorder swap,reorder sw,app,app]
    exact h _ (pos ts st F f) a l)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
