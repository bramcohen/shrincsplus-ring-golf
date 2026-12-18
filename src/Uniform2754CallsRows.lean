import Alias29PortProb

/-! Adaptive sampling of independent rows. -/
namespace Uniform2754.Calls.Rows
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 220000

variable {V K : Type} {m : ℕ} (route : (Fin m → V) → Fin m → K)
abbrev Values (V : Type) (m n : ℕ) := Fin (n+1) → Fin m → V
abbrev Input (K V : Type) (m n : ℕ) := (Fin n → K → V) × (Fin m → V)

def draw : ∀ n, Input K V m n → Values V m n
  | 0,p => fun _ => p.2
  | n+1,p =>
    let a := draw n (Fin.tail p.1,p.2)
    Fin.cons (fun i => p.1 0 (route (a 0) i)) a

private theorem splitRows {B : Type} [Fintype B] (n : ℕ)
    (F : (Fin (n+1) → B) → ℝ) :
    (𝔼 r, F r) = 𝔼 b, 𝔼 t : Fin n → B, F (Fin.cons b t) := by
  rw [← ex_equiv (Fin.consEquiv fun _ : Fin (n+1) => B),ex_prod]
  rfl

variable [Fintype V] [Nonempty V] [DecidableEq V] [Fintype K] [DecidableEq K]

theorem uniform (inj : ∀ a, Function.Injective (route a)) (n : ℕ) (F : Values V m n → ℝ) :
    (𝔼 p : Input K V m n, F (draw route n p)) = 𝔼 c, F c := by
  induction n with
  | zero =>
    rw [ex_prod]
    simp only [draw,Fintype.expect_const]
    exact ex_equiv (Equiv.funUnique (Fin 1) (Fin m → V)).symm F
  | succ n ih =>
    rw [ex_prod]
    conv_lhs => rw [splitRows n,expect_comm]
    conv_rhs => rw [splitRows (n+1),expect_comm,← ih,ex_prod]
    refine expect_congr rfl fun t _ => ?_
    rw [expect_comm]
    refine expect_congr rfl fun b _ => ?_
    let a := draw route n (t,b)
    have q := ex_pull (V:=V) id (fun v => by simp [filter_eq']) _ (inj (a 0))
      (fun x => F (Fin.cons x a))
    simpa only [draw,Fin.tail_cons,Fin.cons_zero,id,a] using q

#print axioms uniform
end
end Uniform2754.Calls.Rows
