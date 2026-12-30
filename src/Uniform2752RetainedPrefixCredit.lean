import Uniform2752RetainedPrefixInterval

/-! Exit credits are indexed by source, not by label. At most one
label can still have a particular source as its last record. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {I X : Type} {q u : ℕ}

theorem collect [Fintype X] [DecidableEq X] (s : Ledger I (Fin q) X) (P : Finset (Fin q))
    (credit : X → ℚ) (nn : ∀ x, 0 ≤ credit x) :
    ∑ l ∈ P, (s.1.val l).elim 0 credit ≤ ∑ x, credit x := by
  let f := fun l x => if s.1.val l = some x then credit x else 0
  have row (l : Fin q) : (s.1.val l).elim 0 credit = ∑ x, f l x := by
    cases h : s.1.val l with
    | none => simp [f,h]
    | some x => simp [f,h]
  simp_rw [row]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases h : ∃ l ∈ P, s.1.val l = some x
  · obtain ⟨l,hl,e⟩ := h
    rw [sum_eq_single_of_mem l hl]
    · exact (if_pos e).le
    intro j _ ne
    exact if_neg fun a => ne (s.1.property j l x a e)
  have no : ∀ l ∈ P, f l x = 0 := fun l hl => if_neg fun e => h ⟨l,hl,e⟩
  rw [sum_eq_zero no]
  exact nn x

variable (o : Fin u) (B : Finset (Fin q)) (p : X → Interval)
    (pick : X → I → Fin q) (extra : X → X → ℚ)
    (x : X) (s : Ledger I (Fin q) X)

def scale (a : Interval) : ℚ := 2048 * 2^(a.finish-a.start)

theorem scale_pos (a : Interval) : 0 < scale a := by unfold scale; positivity

theorem continued_sum (yes : (p x).continued = true)
    (only : ∃ l, s.2.image (pick x) = {l}) (nn : ∀ y, 0 ≤ extra x y) :
    ∑ l, residual o B p pick extra x s l ≤ 1 / 2^((p x).finish-(p x).start) := by
  obtain ⟨l,hl⟩ := only
  rw [sum_eq_single_of_mem l (mem_univ _)]
  · have nonneg : 0 ≤ (s.1.val l).elim 0 (extra x) := by
      cases s.1.val l with
      | none => exact le_rfl
      | some y => exact nn y
    simp only [residual,hl,mem_singleton,if_true,Interval.rate,yes]
    exact max_le (by positivity) (sub_le_self _ nonneg)
  intro j _ ne
  simp [residual,hl,ne]

#print axioms collect
#print axioms continued_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
