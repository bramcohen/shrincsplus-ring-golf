import Uniform2754ChainRimStack

/-! Computable twin of `finalRows`: `menuSlots` and `firstLoss` take a predicate `Fin 4 → Prop` and
decide it classically, so the kernel cannot reduce `finalRows`. `finalRowsD` decides mask membership
with the Finset instance; `finalRows_eq` identifies the two. Three small entries reduce by
`decide +kernel`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
set_option maxRecDepth 100000

def firstLossD (v : Finset (Fin 4)) : List (Fin 4) → Option (Fin 4)
  | [] => none
  | d::ds => if d ∈ v then some d else firstLossD v ds

def menuSlotsD (v : Finset (Fin 4)) := ([0,1,2,3] : List (Fin 4)).filter (fun i => decide (i ∈ v))

noncomputable def finalRowsD (q h : ℕ) (v : Finset (Fin 4)) (big : Bool) : Tickets :=
  let s := ChainRim.program q 0
  let z := Ordinary2754.cap q
  let tail := iLayer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later q big) (lateI q big) oneTicket (menuSlotsD v)
  match firstLossD v [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j, j ∈ v → j=i) then
      let C := catalogue i (ceilingDepth i)
      cook (basket (ceilingDepth i) C (s.late i) (later q big))
        (fun n => lateI q big (supportedAt (ceilingDepth i) C n))
        oneTicket s.fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q z i h)
    else tail
  | none => tail

theorem firstLoss_eq (v : Finset (Fin 4)) (l : List (Fin 4)) :
    Wide.History2754.firstLoss (fun i => i ∈ v) l = firstLossD v l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    unfold Wide.History2754.firstLoss firstLossD
    by_cases h : d ∈ v
    · simp only [h, if_true]
    · simp only [h, if_false, ih]

theorem menuSlots_eq (v : Finset (Fin 4)) : menuSlots (fun i => i ∈ v) = menuSlotsD v := by
  unfold menuSlots menuSlotsD
  congr 1
  funext i
  exact decide_eq_decide.mpr Iff.rfl

theorem finalRows_eq (q h : ℕ) (v : Finset (Fin 4)) (big : Bool) :
    finalRows q h v big = finalRowsD q h v big := by
  unfold finalRows finalRowsD
  rw [firstLoss_eq, menuSlots_eq]
  cases firstLossD v [0,1,2,3] <;> dsimp only

theorem q1 : finalRowsD 3 0 ∅ false 0 0 0 ≤ 1 := by decide +kernel
theorem q2 : finalRowsD 3 0 {0} false 1 0 0 ≤ 2^400 := by decide +kernel
theorem q3 : finalRowsD 3 0 {2} false 1 0 0 ≤ 2^400 := by decide +kernel

#print axioms finalRows_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP
