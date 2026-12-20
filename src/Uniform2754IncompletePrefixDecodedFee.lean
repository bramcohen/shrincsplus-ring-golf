import Uniform2754IncompletePrefixStopState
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
variable {i : ℕ} {x : Ticket} {y b : Bucket q}

def siteGap (k : Fin 3) (x y : Ticket) (r : ℕ) :=
  (((Event.path k y).site r).val - (((Event.path k x).site r).val : ℤ) + 1024) % 2049 - 1024

theorem gapFee (k : Fin 3) (x v : Ticket) (r : ℕ) (d : ℤ)
    (lo : -4 ≤ d) (hi : d ≤ 4)
    (pin : Stopped.pin (Event.path k v) (Event.path k x) i r d) :
    priorFee d = priorFee (siteGap k x v r) := by
  have eq : d.natAbs = (siteGap k x v r).natAbs := by
    unfold Stopped.pin releaseFrame FrameOf.atSite Geometry.same Geometry.orient at pin
    simp only [Geometry.size,pow_zero,one_mul,sub_self,add_zero] at pin
    unfold siteGap
    split at pin <;> omega
  unfold priorFee
  rw [eq]

def decodedRate (k : Fin 3) (i : ℕ) (x : Ticket) (y : Bucket q) (r : Fin q → ℕ) (a : Fin q) : ℚ :=
  if r a = i+1 ∧ Stopped.centered k x y a (i+1) then 2 else
    if r a = 0 then 1 else baseFee (i+1) (r a) * priorFee (siteGap k x (y a) (r a))

theorem decodedEq (P : Stopped.Plan k i x b) (hi : i < 44)
    (hy : Uniform2754.HighSource.history P.box y) :
    (P.incoming hi).rate = decodedRate k i x y P.stop := by
  funext a
  unfold Incoming.rate baseRate decodedRate Stopped.centered
  have u : a ∈ (P.incoming hi).U ↔ P.stop a = 0 := by
    change a ∈ univ.filter (fun z => P.stop z = 0) ↔ _
    simp
  simp only [releaseCenter P hi hy a,u]
  by_cases zero : P.stop a = 0
  · simp [zero]
  have rel := releaseDelta P hi hy a
  rw [if_neg zero] at rel
  rw [gapFee k x (y a) (P.stop a) _ rel.1 rel.2.1 rel.2.2]
  split_ifs <;> rfl

#print axioms decodedEq
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
