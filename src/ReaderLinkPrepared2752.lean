import ReaderLinkExceptions2752

/-! ReaderLinkPrepared2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open Uniform2754.Compiler
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid

structure Preparation (N : ℕ) where
  sz : Sizes
  K : Type
  V : Type
  gate : ReaderGateP sz K V
  raw : Raw sz Bool
  labels : K × Coord → Label
  records : Records
  background : Tp N → Query → BitVec 256

namespace Preparation

def exceptionAt (p : Preparation N) (d : Tp N) :=
  p.records.Exception (Records.publicRead p.gate p.raw p.labels (p.background d) d)

def schedule (p : Preparation N) :=
  installedSchedule p.records.rule p.gate p.raw p.labels N

theorem cover (p : Preparation N) (d : Tp N) (bad : p.exceptionAt d) :
    p.schedule.Inversion p.records.two p.records.three (words N d) :=
  p.records.installed_exception p.gate p.raw p.labels (p.background d) d bad

variable {E : Type} [Fintype E] {D : Finset Query} (Us : LocalPool E D N → Prop)

abbrev Family := {e : E × Tables D // Exterior Us e} → Half → Half → Preparation N

variable (P : Family Us)

def event (ω : LocalPool E D N) (i j : Half) :=
  Us ω ∧ ∃ h : Exterior Us (ω.1,ω.2.1), (P ⟨(ω.1,ω.2.1),h⟩ i j).exceptionAt ω.2.2

theorem off (ω : LocalPool E D N) (i j : Half) (no : ¬ Us ω) : ¬ event Us P ω i j :=
  fun h => no h.1

def paths : Paths Us (event Us P) := by
  intro e i j
  let p := P e i j
  refine p.schedule.path p.records.two p.records.three _ ?_
  rintro d ⟨_,h,bad⟩
  exact p.cover d bad

theorem bound (cap : N ≤ 2^127) :
    (∑ ω, ∑ i, ∑ j, ind (event Us P ω i j)) ≤
      ((Fintype.card (LocalPool E D N) : ℚ) * (2 ^ 128 * 2 ^ 128)) *
        (6 * (N : ℚ) * floorQ ^ 2) :=
  linkPopulation Us (event Us P) cap (off Us P) (paths Us P)

#print axioms cover
#print axioms off
#print axioms paths
#print axioms bound
end Preparation
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
