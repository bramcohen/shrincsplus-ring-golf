import Uniform2752NonceLinkPairs

/-! NonceLinkReadout2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf Finset
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000
namespace LinkReadout
variable {N : ℕ}

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
variable {E : Type} [Fintype E] {D : Finset Query}
    (Us : LocalPool E D N → Prop) (L : LocalPool E D N → Half → Half → Prop)

def Exterior (e : E × Tables D) := ∃ d, Us (e.1,e.2,d)

def Paths := ∀ (e : {e : E × Tables D // Exterior Us e}) (i j : Half),
  Path (fun d => L (e.val.1,e.val.2,d) i j)

theorem linkPopulation (cap : N ≤ 2^127) (off : ∀ ω i j, ¬ Us ω → ¬ L ω i j)
    (p : Paths Us L) :
    (∑ ω, ∑ i, ∑ j, ind (L ω i j)) ≤
      ((Fintype.card (LocalPool E D N) : ℚ) * (2 ^ 128 * 2 ^ 128)) *
        (6 * (N : ℚ) * floorQ ^ 2) :=
  WalkGates.hL_pop_of_localPool cap Us (Exterior Us) L (fun _ d h => ⟨d,h⟩) off
    (fun e i j => (p e i j).nonterm) (fun e i j => (p e i j).pairEvent)
    (fun e i j => (p e i j).cover) (fun e i j => (p e i j).nonterm_bound)
    (fun e i j => (p e i j).pair_bound)

#print axioms linkPopulation
end LinkReadout
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
