import Uniform2754IncompletePrefixDecodedFee
import Uniform2754IncompletePrefixDateInj
import Uniform2754IncompletePrefixSampleBound
import Uniform2754IncompleteSelectedEvidence
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
variable {x : Ticket} {y : Bucket q} {hn : 0 < q} {d : ℕ}

def decodedCost (k : Fin 3) (j : Fin 44) (x : Ticket) (y : Bucket q)
    (d : ℕ) (r : Fin q → ℕ) := orderedCost univ (decodedRate k j.val x y r) d

theorem traceBridge {T : Type} (s : Finset T) (decode : T → Fin q → ℕ)
    (charge : T → ℚ) (pos : ∀ a ∈ s, 0 ≤ charge a)
    (cover : ∀ (p : Fin j.val → Stopped.Action q) (r : Fin q → ℕ),
      Stopped.Evidence k x y p r →
        ∃ a ∈ s, decode a = r ∧ decodedCost k j x y d r ≤ charge a) :
    rawSample k j hn x y d ≤ ∑ a ∈ s, charge a := by
  let _ : DecidableEq T := Classical.typeDecidableEq T
  let S := (Stopped.family k x hn j.isLt).filter
    (fun z => Uniform2754.HighSource.history z.box y)
  have pick (z : ↥S) :
      ∃ a ∈ s, decode a = z.val.state.r ∧ orderedCost univ z.val.state.rate d ≤ charge a := by
    obtain ⟨mem,h⟩ := mem_filter.mp z.property
    obtain ⟨p,e⟩ := Stopped.evidenceOfFamily hn j.isLt mem h
    obtain ⟨a,ha,eq,le⟩ := cover p z.val.state.r e
    refine ⟨a,ha,eq,?_⟩
    have same : z.val.state.rate = decodedRate k j.val x y z.val.state.r := by
      obtain ⟨b,_,hb⟩ := mem_image.mp mem
      rw [←hb] at h ⊢
      exact decodedEq (Stopped.planOf hn b.property) j.isLt h
    rw [same]
    exact le
  choose f spec using pick
  have inj : Set.InjOn f (S.attach : Set (↥S)) := by
    intro a _ b _ eq
    exact Subtype.ext (dateInj k j hn x y a.property b.property
      ((spec a).2.1.symm.trans ((congrArg decode eq).trans (spec b).2.1)))
  have sub : S.attach.image f ⊆ s := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    exact (spec z).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun a ha _ => pos a ha)
  rw [sum_image inj,rawSample,←sum_attach S (fun z => orderedCost univ z.state.rate d)]
  exact sum_le_sum fun z _ => (spec z).2.2

#print axioms traceBridge
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
