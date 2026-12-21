import Uniform2754IncompleteD1Physical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Layout _root_.Uniform2754.D1.Fresh
open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily

def anchoredClass (k : Fin 3) (j : Fin 44) (short : j.val ≤ 27) (z : ℕ × ℕ)
    (charges : ℕ → ℚ)
    (checked : ∀ a ∈ 28::plan j k, z.1 ≤ a →
      anchorCost rankPrice ⟨Event.width k,a,j.val⟩ z ≤ charges a) :
    ClassEnvelope k j z charges :=
  physicalEnvelope short charges (fun q hq _ => coverTurns k j short q hq z) checked

theorem anchoredMoments (k : Fin 3) (j : Fin 44) (short : j.val ≤ 27) (i : Fin 28)
    (prices : ℕ × ℕ → ℕ → ℚ) (cost : ℕ × ℕ → ℕ) (w : ℕ) (scale : ℚ) (hs : 0 ≤ scale)
    (room : (1 + ∑ z ∈ classes (i.val+1), cost z) * 9^(i.val+1) < 2^w)
    (checked : ∀ z ∈ classes (i.val+1), ∀ a ∈ 28::plan j k, z.1 ≤ a →
      anchorCost rankPrice ⟨Event.width k,a,j.val⟩ z ≤ prices z a)
    (round : ∀ z ∈ classes (i.val+1),
      selectedPrice (Event.width k) z.1 (i.val+1) (plan j k) (prices z) * scale ≤ cost z)
    (d : ℕ) :
    (moments j k i d : ℚ) * scale ≤
      (d.factorial : ℚ) * _root_.Uniform2754.SideEval.Wide.digit w d
        (profileSum (classes (i.val+1)) cost (classRates (i.val+1)) w) * rateScale k j ^ d :=
  anchorMoments k j i prices cost w scale hs room
    (fun z hz => anchoredClass k j short z _ (checked z hz)) round d

#print axioms anchoredClass
#print axioms anchoredMoments
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
