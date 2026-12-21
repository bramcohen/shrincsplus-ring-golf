import Uniform2754IncompleteD1AnchorMoment
import Uniform2754IncompleteD1Tariff
import Uniform2754IncompleteD1RootBound
import Uniform2754IncompleteD1FamilyCover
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

def envelope (k : Fin 3) (j : Fin 44) (short : j.val ≤ 27) (z : ℕ × ℕ)
    (price : Price) (charges : ℕ → ℚ)
    (physical : ∀ q ≤ 28, z ∈ classes q →
      ∃ p : LateCount.Full.Alive.Prefix.Frame.ExactProof k price z (classBill k j q z), LateCount.Full.Alive.Prefix.LoadFamily.regular p)
    (checked : ∀ a ∈ 28::plan j k, z.1 ≤ a →
      anchorCost price ⟨Event.width k,a,j.val⟩ z ≤ charges a) :
    ClassEnvelope k j z charges := by
  let r : Row := ⟨Event.width k,0,j.val⟩
  have hw : 1 < Event.width k := by fin_cases k <;> decide
  let N := (28::plan j k).sum
  have memLe (a : ℕ) (ha : a ∈ 28::plan j k) : a ≤ N :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) a ha
  have shape := rootBound price r z hw short N
  refine ⟨shape.choose,shape.choose_spec.1,?_,?_⟩
  · intro q hq hz
    obtain ⟨p,ok⟩ := physical q hq hz
    rw [←massBill]
    have e := (shape.choose_spec.2 q (hq.trans (memLe 28 List.mem_cons_self))).1
    exact (LateCount.Full.Alive.Prefix.LoadFamily.familyCover p ok).trans e.le
  intro a ha hc
  exact (shape.choose_spec.2 a (memLe a ha)).2.trans (checked a ha hc)

#print axioms envelope
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
