import Uniform2754CarrierRawFlow
import Uniform2754CarrierRestore

/-! Evaluate the occupied rows in forward order, skipping impossible edges. -/
namespace Uniform2754.CarrierRawMenu
open Finset CarrierDerivative

def edge (B a b : ℕ) : List ℕ → ℕ
  | [] => 0
  | w::ws => (if a+marks w = b then weight B w else 0) + edge B a b ws

theorem edge_eq (B : ℕ) (f : Slot) (a b : ℕ) : edge B a b (f a) = flow B f a b := by
  unfold flow
  induction f a with
  | nil => rfl
  | cons w ws ih => simp only [edge,List.map_cons,List.sum_cons,ih,point,mul_ite,mul_one,mul_zero]

theorem edge_off (B a b : ℕ) (ws : List ℕ) (h : ¬(a ≤ b ∧ b ≤ a+7)) :
    edge B a b ws = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : marks w < 8 := Nat.mod_lt _ (by decide)
    rw [edge,if_neg (by omega),ih,zero_add]

def fastStep (n B : ℕ) (u : ℕ → ℕ) (f : Slot) (b : ℕ) :=
  total (fun a => if a ≤ b ∧ b ≤ a+7 then u a * edge B a b (f a) else 0) n

theorem fastStep_eq (n B : ℕ) (u : ℕ → ℕ) (f : Slot) :
    fastStep n B u f = step n B u f := by
  funext b
  rw [fastStep,total_eq,step]
  refine sum_congr rfl fun a _ => ?_
  split
  · rw [edge_eq]
  · rename_i h
    rw [← edge_eq,edge_off _ _ _ _ h,mul_zero]

/-- A table may cache all the entries in the active interval. -/
def agrees (n : ℕ) (u v : ℕ → ℕ) := ∀ a, a < n → u a = v a

theorem cached {n B : ℕ} {u v : ℕ → ℕ} {f : Slot} {fs : List Slot} {a : ℕ}
    (prev : agrees n u (fs.foldl (step n B) (point a)))
    (ok : every (fun i => decide (v i = fastStep n B u f i)) n = true) :
    agrees n v ((fs ++ [f]).foldl (step n B) (point a)) := by
  intro b hb
  rw [of_decide_eq_true (every_true _ ok b hb),fastStep_eq,List.foldl_append,List.foldl_cons,
    List.foldl_nil,step,step]
  exact sum_congr rfl fun i hi => by rw [prev i (mem_range.mp hi)]

theorem start (n B a : ℕ) : agrees n (point a) ([].foldl (step n B) (point a)) :=
  fun _ _ => rfl

theorem read_cached {n B a j e l : ℕ} {fs : List Slot} {u v : ℕ → ℕ}
    (mass : agrees n u (fs.foldl (step n 1) (point a)))
    (values : agrees n v (fs.foldl (step n B) (point a)))
    (h : a+j < n) (len : fs.length ≤ 4) (hl : l < 29) (small : u (a+j) < B) :
    v (a+j) / B^(l+29*e) % B = bucket (paths fs a) j e l := by
  rw [values _ h]
  rw [mass _ h] at small
  exact read_flow fs h len hl small

#print axioms cached
#print axioms read_cached
end Uniform2754.CarrierRawMenu
