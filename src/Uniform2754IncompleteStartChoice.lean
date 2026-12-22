import Uniform2754IncompleteStartThreshold
import Uniform2754IncompleteStartPairs
import Uniform2754IncompletePrefixSideChoice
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

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout


theorem startMixed (m q L h c : ℕ) {b d : Threshold}
    (nb : ∀ y i z, 0 ≤ b y i z) (nd : ∀ y i z, 0 ≤ d y i z)
    (P : _root_.Uniform2754.IncompleteRows.Primary)
    (scalar : startFlags m q L h c b P.p ≤ (P.scalar : ℚ))
    (degree : ∀ e ∈ range (q+1-c), startDegrees m q L h c e d ≤ (P.degree e : ℚ)) :
    Nonempty (OutlineInvoice (pairedCoverSet m q L) q L h c P) := by
  refine ⟨⟨flagged L h c b P.p,fun o e => unflagged L h c d e o,?_,?_,
    (startFlagSum m q L h c nb (show 0 < (P.p : ℚ) from P.positive)).trans scalar,?_,?_⟩⟩
  · intro o _
    exact flaggedNN L h c nb P.p.property o
  · intro o _ e _
    exact singleNN (degreeCostNN L h c e (nd o.start)) o
  · intro e he
    refine (sum_le_sum_of_subset_of_nonneg (pairedSub m q L) ?_).trans
      ((startDegreeSum m q L h c e nd).trans (degree e he))
    intro o _ _
    exact singleNN (degreeCostNN L h c e (nd o.start)) o
  intro o _
  by_cases eq : o.pattern.degree = o.pattern.route.length
  · exact ⟨d o.start,nd o.start,Or.inl fun e _ => by simp [unflagged,singleUse,eq]⟩
  exact ⟨b o.start,nb o.start,Or.inr (by simp [flagged,repeatedUse,eq])⟩

def StartChoice (m q L h c : ℕ) (P : _root_.Uniform2754.IncompleteRows.Primary) :=
  ∃ b : Threshold, (∀ y i z, 0 ≤ b y i z) ∧
    (unitTotal m q L P.p (byStart L h c b P.p) ≤ (P.scalar : ℚ) ∨
      (startFlags m q L h c b P.p ≤ (P.scalar : ℚ) ∧
        ∃ d : Threshold, (∀ y i z, 0 ≤ d y i z) ∧
          ∀ e ∈ range (q+1-c), startDegrees m q L h c e d ≤ (P.degree e : ℚ)))

theorem StartChoice.invoice {m h c : ℕ} {P : _root_.Uniform2754.IncompleteRows.Primary}
    (choice : StartChoice m q L h c P) :
    Nonempty (OutlineInvoice (pairedCoverSet m q L) q L h c P) := by
  obtain ⟨b,nn,branch⟩ := choice
  rcases branch with scalar|⟨cap,d,nd,degree⟩
  · obtain ⟨inv⟩ := startInvoice m q L h c nn P scalar
    exact inv.restrictTo (pairedSub m q L)
  exact startMixed m q L h c nn nd P cap degree

#print axioms StartChoice.invoice
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
