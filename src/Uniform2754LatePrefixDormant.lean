import Uniform2754LatePrefixPin

/-! Pay a new point probability from a dormant lane's stored fee.
A discounted release cannot return before the horizon, so it is
safe to keep only one unit for that release. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t r fee : ℕ} {H : Ticket → Prop} {s : Site} {g : GoalSite}

inductive Dormant (k : Fin 3) (x : Ticket) (j : ℕ) (H : Ticket → Prop) : ℕ → ℕ → Prop where
  | virgin (e : H = fun y => Event.owner k y ≠ Event.owner k x) : Dormant k x j H 0 1
  | released {r : ℕ} {d : ℤ} {fee : ℕ} (rel : Release k (Event.path k x) r H d)
      (paid : fee = priorFee d ∨ (j < r+8 ∧ fee = 1)) : Dormant k x j H r fee

theorem Dormant.exposed (h : Dormant k x j H r fee) : Exposed k r H := by
  cases h with
  | virgin e =>
    subst H
    intro a ha n y b hy
    have same : Event.owner k (Wide.replace y a b) = Event.owner k y := by
      apply Fin.ext
      simp only [Event.owner,Wide.owner]
    rw [same]
    exact hy
  | released rel _ => exact rel.ready

theorem Dormant.age (h : Dormant k x j H r fee) (time : r ≤ t)
    (far : distanceAtLeast ((Event.path k x).site t) s g.distance)
    {y : Ticket} (hy : pin k t H s y) (old : 0 < r) : r+8 ≤ t := by
  cases h with
  | virgin _ => omega
  | released rel _ => exact (rel.age time far hy).1

theorem Dormant.price (h : Dormant k x j H r fee) (time : r ≤ t) (le : t ≤ j)
    (hi : t ≤ 44) (far : distanceAtLeast ((Event.path k x).site t) s g.distance) :
    probability (pin k t H s) ≤ probability H * (fee * rate k t g (r == 0)) := by
  cases h with
  | virgin e =>
    subst H
    have swap : pin k t (fun y => Event.owner k y ≠ Event.owner k x) s =
        (fun y => (Event.path k y).site t = s ∧ Event.owner k y ≠ Event.owner k x) :=
      funext fun _ => propext and_comm
    rw [swap,Nat.cast_one,one_mul]
    exact firstActivation k x hi g s far true
  | @released r d w rel paid =>
    have pos := rel.pos
    rw [show (r == 0) = false by simp [Nat.ne_of_gt pos]]
    rcases paid with eq|⟨late,eq⟩
    · rw [eq]
      exact rel.price time (by omega) far
    have zero : probability (pin k t H s) = 0 := by
      unfold probability avg
      rw [sum_eq_zero,zero_div]
      intro y _
      apply if_neg
      intro hy
      have := (rel.age time far hy).1
      omega
    rw [zero]
    exact mul_nonneg (probNN _) (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

#print axioms Dormant.price
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
