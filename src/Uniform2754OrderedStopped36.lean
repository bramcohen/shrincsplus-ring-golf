import Uniform2754OrderedStopCharge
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

theorem paid36 (i : I) (x : Ticket) (U : I → Finset Ticket)
    (H : Ticket → Prop) (sel : U i = batchOf H)
    (free : Exposed k (36+g) H) (later : Exposed k (36+g+1) H)
    (pre : 36+g < 44)
    (start : ∀ d ≤ g, ∀ y ∈ U i, (firstFrame k (force 35 d (len g d) x) 35).atSite g
      ((Event.path k y).site (36+g)) (1024+size g))
    (st : I → Status) (M r : I → ℚ)
    (hh : ∀ d ≤ g, ∀ j, j ≠ i → Flex.Input (Event.path k) (Event.path k (force 35 d (len g d) x)) (U j)
      (st j) (fun b => if b then M j*r j else M j))
    (nonempty : (U i).Nonempty) :
    let C := ((U i).card:ℚ)
    let S := fun j : Option I => j.elim Status.centered (fun a => if a=i then .pending else st a)
    let B := fun j : I => if j=i then C else M j
    let R := fun j : Option I => j.elim (1:ℚ) (fun a => if a=i then oldFee 35 g else r a)
    (∑ d ∈ range (g+1), (∑ a ∈ Fintype.piFinset U, avg (finalMean
      (Event.path k (force 35 d (len g d) x)) (Event.path k ∘ a))) / 2^(len g d)) ≤
       (∏ j, B j) * trailPrice S R := by
  intro C S B R
  let D := fun j : Option I => j.elim (1:ℚ) B
  let W := fun j (b : Bool) => if b then B j * R (some j) else B j
  refine (charge i x U H sel free pre start S W rfl ?_ nonempty).trans_eq ?_
  · intro d dg j
    by_cases e : j=i
    · subst j
      simp only [ticketRoles,S,W,R,B,Option.elim,if_pos rfl,if_true,C,sel]
      exact oldInput (p:=35) (g:=g) (x:=force 35 d (len g d) x)
        (by decide) (by decide) (by omega) pre later
    simp only [ticketRoles,S,W,R,B,Option.elim,if_neg e]
    exact hh d dg j e
  · have eq : extra 1 W = fun j b => if b then D j * R j else D j := by
      funext j b
      cases j <;> cases b <;> simp [extra,D,W,R]
    rw [eq,amountProduct,Fintype.prod_option]
    simp [D]
#print axioms paid36
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
