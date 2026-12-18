import Uniform2754ChainWarmProofTraceAgeIntake
import Uniform2754ChainWarmProofTraceForwardRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse
open WarmCore.Token (large accumulate)
open WarmCore.Intake (Occupancy Bank)
set_option exponentiation.threshold 65536

def occ (W : Marked → ℕ) : Occupancy := fun k i g c F G C => W ⟨⟨k,i,g,c⟩,F,G,C⟩
def bank (r : Key → ℕ) : Bank := fun l i g F G => r ⟨l,0,0,i,g,F,G⟩

theorem readEq (r : Key → ℕ) (k i g c F G C : ℕ) :
    WarmCore.Intake.read (bank r) k i g c F G C =
      readRate r (lookupEmission ⟨⟨k,i,g,c⟩,F,G,C⟩) := by
  simp only [WarmCore.Intake.read,bank,readRate,col,lookupEmission,parent,shiftEq,decide_eq_true_eq]
  by_cases hf : F=1 <;> simp [hf,large]

theorem packedAge (W : Marked → ℕ) (u q p R k i g F G : ℕ) :
    cover u q p W ⟨⟨k,i,g,0⟩,F,G,0⟩ R =
    WarmCore.Intake.foldAge (occ W) q (denom u (index p)) (numer u (index p)) R k i g F G := by
  rw [coverEq]
  simp only [ages,sum_sigma,extend,ageWord,Counts.size,WarmCore.Intake.foldAge,occ,
    Fallback.accEq,Fallback.addEq,Nat.add_zero]

theorem cellEq (W : Marked → ℕ) (u q p d : ℕ) (hd : 0<d)
    (ha : 0 < denom u (index p)) :
    sampler u q p d d W large =
    WarmCore.Intake.cells (occ W) q (denom u (index p)) (numer u (index p)) := by
  funext k i g F G m
  unfold sampler WarmCore.Intake.cells
  dsimp only
  rw [packedAge,divScale _ _ _ hd (pow_pos ha _),shiftEq]
  simp only [large,Counts.size,Nat.add_zero]

theorem checkEntry (q cap : ℕ) (b : Key) (hb : Sized q cap b)
    (W : Marked → ℕ) (u p d : ℕ) (hd : 0<d) (ha : 0 < denom u (index p))
    (A B : WarmCore.Cube) (r : Key → ℕ)
    (ok : WarmCore.Intake.row
      (WarmCore.Intake.cells (occ W) q (denom u (index p)) (numer u (index p)))
      A B (bank r) b.live b.one b.two b.markOne b.markTwo = true) :
    WarmCore.Intake.pass b.live
      (WarmCore.Intake.entries (sampler u q p d d W large) b.live b.one b.two b.markOne b.markTwo)
      (A b.live) (B b.live) (r b) = true := by
  have a := hb.same
  rcases b with ⟨l,n,t,i,g,F,G⟩
  simp only [bucket,Key.mk.injEq] at a
  obtain ⟨_,rfl,rfl,_⟩ := a
  rw [cellEq W u q p d hd ha]
  exact ok

#print axioms readEq
#print axioms packedAge
#print axioms cellEq
#print axioms checkEntry
