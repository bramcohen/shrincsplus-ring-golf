import Uniform2754HighSourceOrderedEventOrdOverflowForce
import Uniform2754HighSourceOrderedEventOrdMultiSlices

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ)

/-- A payoff that only increases when another outcome is appended. -/
def benefits (F : Payout) : Prop := ∀ l o, F l ≤ F (l ++ [o])

theorem extend_one (xs : List Helper) (i : Helper) (F : Payout) (h : benefits F) :
    refFold k a none xs F ≤ refFold k a none (xs ++ [i]) F := by
  induction xs generalizing F with
  | nil =>
    change F [] ≤ refValue k a none i (fun o => F [o])
    have he : refValue k a none i (fun _ => F []) = F [] :=
      constant_back k a i.pattern (F []) 4 _ _
    exact he.ge.trans (ref_mono k a none i (fun o => h [] o))
  | cons j xs ih =>
    rw [List.cons_append,refFold,refFold]
    apply ref_mono
    intro o
    exact ih _ (fun l u => h (o :: l) u)

theorem extend_many (xs ys : List Helper) (F : Payout) (h : benefits F) :
    refFold k a none xs F ≤ refFold k a none (xs ++ ys) F := by
  induction ys generalizing xs with
  | nil => simp
  | cons j ys ih =>
    apply (extend_one k a xs j F h).trans
    simpa using ih (xs ++ [j])

theorem benefits_group (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (n : ℕ)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hn : ∀ i ≤ 16, 0 ≤ tail i)
    (hm : ∀ i < 16, tail i ≤ tail (i+1)) : benefits (groupPay paid fee tail n) := by
  intro l o
  rw [show [o] = o :: [] from rfl,group_slice,List.append_nil]
  let m := collected paid l
  let N := n + companions l
  have hu := joint_increasing m fee tail N hf hn hm
  have hb : groupPay paid fee tail n l = jointPay m fee tail N (fun _ => false) false := by
    simp [groupPay,jointPay,N,m]
  rw [hb]
  apply (hu.mask _ o.1 (by simp) false).trans
  cases o.2
  · exact le_rfl
  exact hu.companion _

#print axioms benefits_group
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
