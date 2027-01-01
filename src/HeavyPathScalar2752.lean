import HeavyPathRates2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

abbrev Amount := ℚ × ℚ
abbrev PairVec := Vec State × Vec State

def atState (u : PairVec) (i : State) : Amount := (u.1 i,u.2 i)
def singleState (i : State) (v : Amount) : PairVec :=
  (fun t => if t = i then v.1 else 0,fun t => if t = i then v.2 else 0)

def scalar (v : Amount) (xy : Amount) : Amount :=
  (v.1 * xy.1, v.2 * xy.1 + v.1 * xy.2)

def localRates (p : Rates) (j : ℕ) (z : Fin 11) (l : Entry) : Amount :=
  (p.plain z l, p.change z l +
    (if z.val = (j+1)/4 then p.normal * p.plain z l else 0))

theorem sparse_left (v : Vec State) (i j t : State) (x : ℚ) :
    left v (fun a b => if a = i ∧ b = j then x else 0) t =
      if t = j then v i * x else 0 := by
  unfold left
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · by_cases h : t = j <;> simp [h]
  · intro s _ ne
    simp [ne]

theorem act (p : Rates) (j : ℕ) (z : Fin 11) (l : Entry) (v : PairVec) :
    push v (action p j z l) =
      singleState l.toState (scalar (atState v l.fromState) (localRates p j z l)) := by
  let m := localRates p j z l
  have e : action p j z l =
      (⟨fun a b => if a = l.fromState ∧ b = l.toState then m.1 else 0,
        fun a b => if a = l.fromState ∧ b = l.toState then m.2 else 0⟩ : Block State) := by
    by_cases h : z.val = (j+1)/4
    · simp only [action,if_pos h,withNormal]
      congr 1
      funext a b
      by_cases g : a = l.fromState ∧ b = l.toState <;> simp [g,m,localRates,h]
    · simp [action,h,m,localRates]
  rw [e]
  apply Prod.ext <;> funext t <;>
    by_cases h : t = l.toState <;>
    simp only [push,sparse_left,singleState,Pi.add_apply,h,if_true,if_false,
      scalar,atState,zero_add,m]

theorem chain {n : ℕ} (s : ℕ → State) (B : Fin n → Block State) (x : Fin n → Amount)
    (one : ∀ z v, push v (B z) =
      singleState (s (z.val+1)) (scalar (atState v (s z.val)) (x z))) (u : Amount) :
    (List.ofFn B).foldl push (singleState (s 0) u) =
      singleState (s n) ((List.ofFn x).foldl scalar u) := by
  induction n generalizing s u with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.foldl_cons,List.foldl_cons,one]
    have self : atState (singleState (s 0) u) (s 0) = u := by simp [atState,singleState]
    rw [Fin.val_zero,self]
    exact ih (fun k => s (k+1)) (fun i => B i.succ) (fun i => x i.succ)
      (fun z v => one z.succ v) _

#print axioms sparse_left
#print axioms act
#print axioms chain
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
