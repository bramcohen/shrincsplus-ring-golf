import Uniform2754HighSourceOrderedEventOrdEarlySchedule

/-! Certificates for subexpressions can be checked independently.
A checkpoint may round individual entries up or prune a subtree if
one scalar bounds all its leaves. -/
namespace Uniform2754.EarlyReplay
open Digit

namespace Table

def covers : Table → Table → Bool
  | a, val b => a.cap ≤ b
  | a, node i x y z =>
    covers (child i low a) x && covers (child i mid a) y && covers (child i high a) z

theorem read_covers (u : Env) (a b : Table) (h : covers a b) : read u a ≤ read u b := by
  induction b generalizing a with
  | val b =>
    simp only [covers, decide_eq_true_eq] at h
    exact Nat.le_trans (read_le_cap u a) h
  | node i x y z hx hy hz =>
    simp only [covers, Bool.and_eq_true] at h
    rw [← read_child u i a, read]
    cases u i
    · exact hx _ h.1.1
    · exact hy _ h.1.2
    · exact hz _ h.2

end Table

namespace Expr
open Table

def Bound (s : Nat) (a : Expr) (x : Table) : Prop :=
  ∀ u, exactValue a u ≤ s ^ degree a * read u x

variable {s n : Nat} {a b : Expr} {x y z : Table}

theorem Bound.input (s : Nat) (x : Table) : Bound s (.input x) x := by
  intro u
  simp [degree, exactValue]

theorem Bound.weaken (h : Bound s a x) (hx : covers x y) : Bound s a y := by
  intro u
  exact Nat.le_trans (h u) (Nat.mul_le_mul_left _ (read_covers u _ _ hx))

theorem Bound.replay (hs : 0 < s) (hc : covers (Expr.replay s n a) x) : Bound s a x :=
  Bound.weaken (sound hs n a) hc

theorem Bound.join (hs : 0 < s) (ha : Bound s a x) (hb : Bound s b y)
    (hc : covers (mix (rounded s) true n x y) z) : Bound s (.join a b) z := by
  refine Bound.weaken ?_ hc
  intro u
  rw [exactValue, degree, Nat.pow_succ, Nat.pow_add, Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul (ha u) (hb u)) ?_
  rw [Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (rounded_upper hs _ _)
    (Nat.mul_le_mul_left _ (read_mix (rounded_increasing s) (rounded_zero hs) u n x y)))

theorem Bound.total (i : Nat) (t : Bool) (ha : Bound s a x)
    (hc : covers (sumAt n i t x) z) : Bound s (.total i t a) z := by
  refine Bound.weaken ?_ hc
  intro u
  rw [exactValue, degree]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (read_sumAt n i t x u))
  cases t <;> simp only [marginal, Bool.false_eq_true, if_false, if_true, Nat.mul_add]
  · exact Nat.add_le_add (ha _) (ha _)
  · exact Nat.add_le_add (Nat.add_le_add (ha _) (ha _)) (ha _)

theorem Bound.network (order : Schedule) (l : List Expr)
    (h : Bound s (nest order l) x) {v : Nat} (hc : cap x ≤ v) (u : Env) :
    integrate order (fun w => weight w l) u ≤ s ^ degree (nest order l) * v := by
  rw [← nest_exact]
  exact Nat.le_trans (h u) (Nat.mul_le_mul_left _ (Nat.le_trans (read_le_cap _ _) hc))

#print axioms Bound.join
#print axioms Bound.total
#print axioms Bound.network
end Expr
end Uniform2754.EarlyReplay
