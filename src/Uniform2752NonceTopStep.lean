import Uniform2752NoncePoolComplete

/-! Identify the physical top fold pair and exact HT3 chain packet. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)

open _root_.Alias29.U2754.Images
open _root_.Alias29.Images.FieldTree (coefsM grpCalls nGrps wirePrfHt seqM)
open _root_.Alias29.Images.Tree (seed128 htN)
open _root_.Alias29.Contest (hQuery)
open Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Program (queryList_cons queryList_bind)
open Uniform2752.CountScreen (layer)
attribute [local irreducible] Bank.book allTrees total
namespace TopReplay

theorem widthAt (c : ℕ) : widthL 3 c = Top.width c := by
  simp [widthL,Top.width]

theorem pairAt (c st : ℕ) (es : List Node) (lo : 13 ≤ c) (hi : c < 22) :
    pairL 3 c st es = Top.foldPair es (c-13) (41-st) := by
  let i : Fin 9 := ⟨c-13,by omega⟩
  have w : widthL 3 c = 43 := by rw [widthAt,Top.width,if_neg (by omega)]
  have ix : (⟨(c - plainL 3) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = i :=
    Fin.ext (Nat.mod_eq_of_lt (show c-13 < 9 by omega))
  have sched : Top.visits (c-13) (41-st) = (layer 3).schedule i (41-st) :=
    Top.visits_eq i ⟨41-st,by omega⟩
  have pad (p : ℕ) : (p < (layer 3).pairs ∧ (layer 3).plain ≤ 2*p+1) ↔ p = 6 := by
    change (p < 7 ∧ 13 ≤ 2*p+1) ↔ p = 6
    omega
  rw [pairL,ix,w,Top.foldPair,sched]
  unfold VerifyChains.Fold.fromList VerifyChains.Fold.table
  simp only [pad]
  rfl

theorem stepAt (lf c st : ℕ) (es : List Node) (x : Node) (hc : c < 22) :
    Top.stepQuery lf c st es x = stepL 3 0 lf c st es x := by
  unfold Top.stepQuery stepL
  rw [show plainL 3 = 13 from rfl]
  by_cases h : c < 13
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,pairAt c st es (by omega) hc]

#print axioms widthAt
#print axioms pairAt
#print axioms stepAt


end TopReplay
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
