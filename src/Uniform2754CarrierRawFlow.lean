import Uniform2754CarrierRawMenu
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Keep total marks in the occupancy index, so one packed number per
destination contains just returns and early marks. -/
namespace Uniform2754.CarrierRawMenu
open Finset Polynomial IncompleteKronecker
noncomputable section

def point (a : ℕ) (b : ℕ) := if a=b then 1 else 0

def weight (B w : ℕ) := fee w * B^(returned w + 29*early w)

def flow (B : ℕ) (f : Slot) (a b : ℕ) :=
  ((f a).map fun w => weight B w * point (a+marks w) b).sum

def step (n B : ℕ) (u : ℕ → ℕ) (f : Slot) (b : ℕ) :=
  ∑ a ∈ range n, u a * flow B f a b

def travel (B b : ℕ) : List Slot → ℕ → ℕ
  | [], a => point a b
  | f::fs, a => ((f a).map fun w => weight B w * travel B b fs (a+marks w)).sum

theorem short (B b : ℕ) (fs : List Slot) (a : ℕ) (h : b < a) :
    travel B b fs a = 0 := by
  induction fs generalizing a with
  | nil => simp [travel,point,ne_of_gt h]
  | cons f fs ih =>
    rw [travel]
    induction f a with
    | nil => rfl
    | cons w ws hw => rw [List.map_cons,List.sum_cons,ih _ (by omega),mul_zero,hw,zero_add]

theorem send_one (B b n : ℕ) (hb : b < n) (fs : List Slot) (a : ℕ) :
    (∑ j ∈ range n, point a j * travel B b fs j) = travel B b fs a := by
  by_cases ha : a < n
  · simp [point,ite_mul,ha]
  · simp [point,ite_mul,ha,short B b fs a (by omega)]

theorem travel_cons (B b n : ℕ) (hb : b < n) (f : Slot) (fs : List Slot) (a : ℕ) :
    travel B b (f::fs) a = ∑ j ∈ range n, flow B f a j * travel B b fs j := by
  rw [travel]
  unfold flow
  induction f a with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
    rw [ih]
    congr 1
    simp only [mul_assoc,← mul_sum,send_one B b n hb]

theorem propagate (B b n : ℕ) (hb : b < n) (fs : List Slot) (u : ℕ → ℕ) :
    fs.foldl (step n B) u b = ∑ a ∈ range n, u a * travel B b fs a := by
  induction fs generalizing u with
  | nil =>
    simp [travel,point,mul_ite,hb]
  | cons f fs ih =>
    rw [List.foldl_cons,ih]
    simp only [step,sum_mul,mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum,travel_cons B b n hb]

theorem forward (n B a b : ℕ) (hb : b < n) (fs : List Slot) :
    fs.foldl (step n B) (point a) b = travel B b fs a := by
  rw [propagate B b n hb,send_one B b n hb]

def pathValue (B a b : ℕ) (ws : List ℕ) :=
  (ws.map fee).prod * B^((indices ws).2.2+29*(indices ws).2.1) *
    point (a+(indices ws).1) b

theorem travel_paths (B b : ℕ) (fs : List Slot) (a : ℕ) :
    travel B b fs a = ((paths fs a).map (pathValue B a b)).sum := by
  induction fs generalizing a with
  | nil => simp [travel,paths,pathValue,indices]
  | cons f fs ih =>
    rw [travel,paths]
    induction f a with
    | nil => rfl
    | cons w ws hw =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,hw]
      rw [ih]
      congr 1
      induction paths fs (a+marks w) with
      | nil => simp
      | cons l ls hl =>
        rw [List.map_cons,List.sum_cons,mul_add,List.map_cons,List.map_cons,List.sum_cons,hl]
        congr 1
        simp only [pathValue,indices,List.map_cons,List.sum_cons,List.prod_cons,weight,
          mul_add,add_assoc a]
        rw [show returned w + (l.map returned).sum +
            (29*early w + 29*(l.map early).sum) =
            returned w+29*early w + ((l.map returned).sum + 29*(l.map early).sum) by omega,
          pow_add]
        ring

def flowPoly (a b : ℕ) (ws : List ℕ) : ℕ[X] :=
  C ((ws.map fee).prod * point (a+(indices ws).1) b) *
    X^((indices ws).2.2 + 29*(indices ws).2.1)

theorem eval_flow (a b B : ℕ) (ps : List (List ℕ)) :
    (ps.map (flowPoly a b)).sum.eval B = (ps.map (pathValue B a b)).sum := by
  induction ps with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons,List.sum_cons,eval_add,ih,List.map_cons,List.sum_cons,
      flowPoly,eval_mul,eval_C,eval_pow,eval_X,pathValue,mul_right_comm]

theorem coeff_flow (a j e l : ℕ) (hl : l < 29) (ps : List (List ℕ))
    (len : ∀ ws ∈ ps, ws.length ≤ 4) :
    (ps.map (flowPoly a (a+j))).sum.coeff (l+29*e) = bucket ps j e l := by
  induction ps with
  | nil => simp [bucket]
  | cons w ws ih =>
    have hw := index_lt returned (fun x => Nat.mod_lt _ (by decide)) w (len w (by simp))
    have ht : ∀ u ∈ ws, u.length ≤ 4 := fun u h => len u (by simp [h])
    unfold bucket at *
    rw [List.map_cons,List.sum_cons,coeff_add,ih ht,List.map_cons,List.sum_cons,
      flowPoly,coeff_C_mul_X_pow]
    congr 1
    simp only [indices,point,Prod.mk.injEq]
    have eqv : (l + 29*e = (w.map returned).sum + 29*(w.map early).sum) ↔
        (w.map early).sum=e ∧ (w.map returned).sum=l := by omega
    by_cases hm : (w.map marks).sum = j <;> simp [hm,eqv]

theorem read_flow {n B a j e l : ℕ} (fs : List Slot) (h : a+j < n)
    (len : fs.length ≤ 4) (hl : l < 29)
    (small : fs.foldl (step n 1) (point a) (a+j) < B) :
    fs.foldl (step n B) (point a) (a+j) / B^(l+29*e) % B =
      bucket (paths fs a) j e l := by
  rw [forward n 1 _ _ h,travel_paths,← eval_flow] at small
  rw [forward n B _ _ h,travel_paths,← eval_flow,kron_decode _ _ small]
  exact coeff_flow a j e l hl _ fun ws hw => (path_length fs a ws hw).trans_le len

#print axioms read_flow

#print axioms forward
#print axioms travel_paths
end
end Uniform2754.CarrierRawMenu
