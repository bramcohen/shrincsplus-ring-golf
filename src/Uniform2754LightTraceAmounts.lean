import Uniform2754LightTraceStrip
import Uniform2754LightMiddleAmountBridge
import Uniform2754LightStageAmounts

/-! UNTESTED. The six stored amounts of load three from the saved trace rows. `traceAmount base tags r b i` is the stage-six
`sixAmount 3` (with the width-free `interiorSix` fee) for `b = 6` and `middleAmount` for the stages before it, with the ordinary
and wild counts read from `r i : TraceRows (traceSetup 2 cuts i)`. `traceAmount_eq` shows it is the first component of
`storedRatioFolded` for `1 ≤ b ≤ 6`: the `six` premise of `terminal_of_strips`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (TraceRows)
open _root_.Uniform2754.LightInteriorSix (interiorSix)
open _root_.Uniform2754.LightInteriorFixed (middleAmount)
open _root_.Uniform2754.LightSixAmount (sixAmount)

theorem sixAmount_congr (q : ℕ) (o1 o2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (w1 w2 : ℕ → ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (h1 : o1 = o2) (h2 : w1 = w2) :
    sixAmount q o1 w1 f = sixAmount q o2 w2 f := by
  subst h1 h2
  rfl

theorem middleAmount_congr (u b : ℕ) (o1 o2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (w1 w2 : ℕ → ℕ)
    (base tag : ℕ → ℕ → ℕ → ℕ) (h1 : o1 = o2) (h2 : w1 = w2) :
    middleAmount u b o1 w1 base tag = middleAmount u b o2 w2 base tag := by
  subst h1 h2
  rfl

def traceAmount (base tags : Fin 3 → ℕ → Menu)
    (r : ∀ i, TraceRows (traceSetup 2 (FittedLoad.three FittedLoad.sixBase).cuts i))
    (b : ℕ) (i : Fin 3) : ℕ :=
  if b = 6 then
    sixAmount 3 (fun k x y z a c t => (r i).ordinary k 6 x y z a c t) (fun k => (r i).wild k 6)
      (fun k x y z a c t => interiorSix k x y z c t)
  else
    middleAmount (Event.width i) b (fun k x y z a c t => (r i).ordinary k b x y z a c t)
      (fun k => (r i).wild k b) (fun m => base i m) (fun m => tags i m)

theorem traceAmount_eq (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ)
    (r : ∀ i, TraceRows (traceSetup 2 (FittedLoad.three FittedLoad.sixBase).cuts i))
    (b : ℕ) (hb1 : 1 ≤ b) (hb6 : b ≤ 6) (i : Fin 3) :
    traceAmount base tags r b i = (FittedLoad.storedRatioFolded base tags hits b i).1 := by
  have ord : ∀ b k x y z a c t, (r i).ordinary k b x y z a c t =
      ((FittedLoad.three FittedLoad.sixBase).inputs 2).ordinary i (b-1) ⟨k,x,y,z,a,c,t⟩ := by
    intro b k x y z a c t
    rw [TraceRows.ordinary_eq]
    rfl
  have wild : ∀ b k, (r i).wild k b = ((FittedLoad.three FittedLoad.sixBase).inputs 2).wild i (b-1) k := by
    intro b k
    rw [TraceRows.wild_eq]
    rfl
  have h1 : ∀ b, (fun k x y z a c t => (r i).ordinary k b x y z a c t) =
      fun k x y z a c t => ((FittedLoad.three FittedLoad.sixBase).inputs 2).ordinary i (b-1)
        ⟨k,x,y,z,a,c,t⟩ := fun b => by
    funext k x y z a c t
    exact ord b k x y z a c t
  have h2 : ∀ b, (fun k => (r i).wild k b) =
      ((FittedLoad.three FittedLoad.sixBase).inputs 2).wild i (b-1) := fun b => by
    funext k
    exact wild b k
  by_cases h6 : b = 6
  · subst h6
    unfold traceAmount
    rw [FittedLoad.storedRatioFolded_amount base tags hits 6 hb1 hb6 i]
    simp only [↓reduceIte]
    exact sixAmount_congr 3 _ _ _ _ _ (h1 6) (h2 6)
  · unfold traceAmount
    rw [if_neg h6, FittedLoad.storedRatioFolded_middle base tags hits b hb1 (by omega) i]
    exact middleAmount_congr (Event.width i) b _ _ _ _ _ _ (h1 b) (h2 b)

#print axioms traceAmount_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
