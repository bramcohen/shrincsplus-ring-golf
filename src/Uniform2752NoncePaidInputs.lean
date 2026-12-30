import Uniform2752NonceObservation
import Uniform2752ReaderMarkerTotal

/-! Service and charge on a usable copy. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial programs PanelData)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
variable {K V M : Type} (w : Trial K)
variable {D : Finset Query} {C : Type}

structure PriorData (v : Trial K) (place : M → P)
    (h : ∀ q, VisitWitness v D C (place q)) (md : MData V)
    (hid : History CappedWriter.size → V → Prop) (loc : Query → P) where
  room : ∀ q, (h q).stop < v.N
  first : ∀ q, ∃ j, (h q).stop ≤ j ∧ (h q).old.First j (place q)
  kept : ∀ q, KeepEarlier (h q)
  b : PanelData v
  panel : ∀ q u, u < (h q).stop → v.Agree u →
    ∀ m k es rel, Run v.p v.tree v.x u = ((Raw.sign m k,es),rel) → v.Prepared b es m rel
  obs : ∀ q, Observation (place q)
  oldEvent : ∀ q u, u < (h q).stop → v.Agree u → freshAt v u →
    (obs q).seen (h q).old.h u → (h q).old.E u ∨ seedAt (h q).old u
  observe : ∀ q u, u < (h q).stop → v.Agree u → freshAt v u →
    v.E u ∨ seedAt v u →
    Marker.middlePlace v.p v.tree v.x md hid loc u ≠ some (place q) → (obs q).seen v.h u

variable (place : M → P) (h : ∀ q, VisitWitness w D C (place q))
    (g : ∀ q, QuarterGate (h q) V) (inj : Function.Injective place)
    {md : MData V} {hid : History CappedWriter.size → V → Prop} {loc : Query → P}
    (data : PriorData w place h md hid loc)
    (coupling : Coupled programs w.sk w.h w.p w.tree w.x w.E w.N)

include inj coupling in
theorem paidInputs :
    ServiceInputs (publicPaths place h g)
      (trialService w place (fun q => ⟨_,data.room q⟩) md hid loc) place
      (fun q => (data.obs q).records (h q)) := by
  refine trialInputs w _ place inj _ md hid loc _ coupling data.b
    (reachedSign place h g inj) (reachedNumber place h g inj) ?_ data.panel ?_ ?_
  · intro q u lt ag _
    exact priorActive (h q) (data.first q) (data.kept q) lt
      (transferred place h g inj q u (Nat.le_of_lt lt)) ag
  · intro q u lt ag fresh before
    have time := lt_trans lt (h q).time
    rcases data.oldEvent q u lt ag fresh (((data.obs q).before (h q) u).mp before) with e | seed
    · exact (h q).clear.2.2 ⟨u,time,e⟩
    · obtain ⟨addr,es,⟨k,rel,e⟩,miss,gen⟩ := seed
      exact (h q).clear.2.1 (gen_list (h q).old.sk (h q).old.p (h q).old.tree
        (h q).old.x time e miss gen)
  · intro q u lt ag fresh event diff
    exact ((data.obs q).after (h q) u).mpr (data.observe q u lt ag fresh event diff)

include h g inj data coupling in
theorem paidBound [Fintype M] :
    119808 * (Fintype.card M : ℚ) ≤ starCount w.p w.tree w.x True w.N +
      119808 * middleCount w.p w.tree w.x md hid True w.N := by
  simp only [starCount,middleCount,true_and]
  rw [Marker.count (fun i : Fin w.N => Star w.p w.tree w.x i.val),
      Marker.count (fun i : Fin w.N => Mid w.p w.tree w.x md hid i.val)]
  exact onBound (publicLaunch place h g inj).real (paidInputs w place h g inj data coupling).service

#print axioms paidInputs
#print axioms paidBound
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
