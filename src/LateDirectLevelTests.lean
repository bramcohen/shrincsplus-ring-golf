import LateDirectScale
import LateDirectSpanBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Scale
open Finset _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

abbrev Test := ℕ → ℕ → ℕ → ℕ → Bool

def audit (U : Bank.Run.Span.Levels) (p : Fin 44) (test : Test) :=
  Bank.every (fun d => if Bank.Run.Span.degree p.val d then
    Bank.every (fun a =>
      Bank.every (fun r => test d a r (U.read p.val d a r)) (29-d-a)) (29-d)
    else true) 29

theorem audit_ok {U : Bank.Run.Span.Levels} {p : Fin 44} {test : Test}
    (ok : audit U p test = true)
    (sound : ∀ d a r z, a+r+d ≤ 28 → test d a r z = true → levels p d a r ≤ z) :
    Rows.Bound p (U.read p.val) := by
  intro d hd a r h
  have top := Bank.every_ok ok d (by omega)
  rw [if_pos ((Rows.degree_ok p d).mpr hd)] at top
  exact sound d a r _ h (Bank.every_ok (Bank.every_ok top a (by omega)) r (by omega))

def add (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => add f n + f n

theorem add_eq (f : ℕ → ℤ) (n : ℕ) : add f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [add]
  | succ n ih => rw [add,ih,sum_range_succ]

def earlyTest (p : Fin 44) (P : ℕ → ℕ × ℕ) : Test := fun d a r z =>
  let f := fun q => (d.factorial:ℤ) * factor (P d) d q * Bank.Run.arg (r+q) (line p a)
  decide (2^72 * add f (d+1) ≤ (z:ℤ) * denominator p d)

def middleTest (P : ℕ → ℚ × ℚ) : Test := fun d a r z =>
  let x := (4*(P d).1).num
  let y := (4*(P d).2).num
  decide ((x:ℚ) = 4*(P d).1) && decide ((y:ℚ) = 4*(P d).2) &&
    decide (middle x y a r ≤ (z:ℤ) * (4*z4))

def finalTest (P : ℕ → ℕ → ℕ → ℕ) : Test := fun d a r z => decide (P d a r ≤ z)

variable {U : Bank.Run.Span.Levels} {p : Fin 44}

theorem early_audit (P : ℕ → ℕ × ℕ) (eq : levels p = early29 p P)
    (ok : audit U p (earlyTest p P) = true) : Rows.Bound p (U.read p.val) := by
  refine audit_ok ok ?_
  intro d a r z h t
  rw [eq]
  apply early_le p P h
  simpa only [earlyTest,decide_eq_true_eq,add_eq,Bank.Run.arg_eq,numerator] using t

theorem middle_audit (P : ℕ → ℚ × ℚ) (eq : levels p = middleTable P)
    (ok : audit U p (middleTest P) = true) : Rows.Bound p (U.read p.val) := by
  refine audit_ok ok ?_
  intro d a r z h t
  rw [eq]
  simp only [middleTest,Bool.and_eq_true,decide_eq_true_eq] at t
  exact middle_le P (by omega) t.1.1 t.1.2 t.2

theorem final_audit (P : ℕ → ℕ → ℕ → ℕ) (eq : levels p = P)
    (ok : audit U p (finalTest P) = true) : Rows.Bound p (U.read p.val) := by
  refine audit_ok ok ?_
  intro d a r z _ t
  rw [eq]
  exact of_decide_eq_true t

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice.Scale
