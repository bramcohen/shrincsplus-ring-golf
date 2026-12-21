import Uniform2754OrderedStopSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Contacts Batch Paths Finset Reentry.Partial Reentry.Partial.Flex Reentry.Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

namespace Stopping
variable {g d : ℕ} {a w : Path} {X I : Type} [Fintype I] [DecidableEq I]

open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalRanks
variable {k : Fin 3}

theorem charge (i : I) (x : Ticket) (U : I → Finset Ticket)
    (H : Ticket → Prop) (sel : U i = batchOf H)
    (free : Exposed k (36+g) H) (pre : 36+g < 44)
    (start : ∀ d ≤ g, ∀ y ∈ U i, (firstFrame k (force 35 d (len g d) x) 35).atSite g
      ((Event.path k y).site (36+g)) (1024+size g))
    (st : Option I → Status) (W : I → Bool → ℚ) (center : st none=.centered)
    (h : ∀ d ≤ g, ∀ j, Flex.Input (ticketRoles k (force 35 d (len g d) x) 35 g i (some j))
      (Event.path k (force 35 d (len g d) x)) (U j) (st (some j)) (W j))
    (nonempty : (U i).Nonempty) :
    (∑ d ∈ range (g+1), (∑ a ∈ Fintype.piFinset U, avg (finalMean
      (Event.path k (force 35 d (len g d) x)) (Event.path k ∘ a))) / 2^(len g d)) ≤
      Flex.amount (extra 1 W) st table8 := by
  rw [←total none g]
  apply sum_le_sum
  intro d hd
  have dg := Nat.le_of_lt_succ (mem_range.mp hd)
  let y := force 35 d (len g d) x
  let C := ((U i).card:ℚ)
  have hc : 0 < C := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  have pat : pattern 35 d (len g d) y := forced _ _ _ _ (by unfold len;omega)
  have tr := fun a => carry_trace k y a pat
  have inp : ∀ j, Input (ticketRoles k y 35 g i j) (Event.path k y)
      (padSet U i j) (st j) (extra (C*2^(len g d)) W j) := by
    rintro (_|j)
    · rw [center]
      change Input (carry k y 35 g) (Event.path k y) (U i) .centered
        (fun _ => C*2^(len g d))
      rcases dg.eq_or_lt with e|lt
      · subst d
        have z := carryInput (p:=35) (g:=g) (x:=y) (by change 36≤36+g;omega) pre.le
          free (fun a _ => at36 a)
        rw [show (35 : Fin 44).val+1+g-36=g by change 36+g-36=g;omega] at z
        unfold C
        rw [sel,show len g g=g by unfold len;omega]
        exact z
      exact early_input (by omega) lt (fun a _ => at36 a) (fun a _ => tr a)
    exact h d dg j
  have q := (spliceActual (p:=35) (g:=g) (x:=y) i U sel free (by decide)
    (by omega) pre (start d dg)).trans
      (exit_table _ _ st _ inp none (by omega) dg (by rw [center];rfl) (fun a _ => tr a))
  rw [scaled] at q
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hc
  exact q.trans_eq (by ring)

#print axioms charge
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
