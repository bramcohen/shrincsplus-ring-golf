import HeavyNearRates2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

open GuardPower.Exchange PhysicalRanks
variable (s : Source q) (l : Timeline) (c : List Arc → ℕ)
  (N : Fin 5) (d : Fin N.val → ↥shifts) (x : Core k)
  (S : Finset (Fin q)) (v : Data)
variable (f a : Setting) (B : Finset (Index k l N q)) (F : ℚ)

theorem blank (nn : 0 ≤ F) : GroupBound v k j l f a 0 F := by
  let b : Fin 11 → Read.Word := fun _ _ => false
  refine GroupBound.of_rows b (fun _ : Fin 0 => 0) (fun _ _ => 0)
    (by simp) (fun i => Fin.elim0 i) ?_
  intro y
  rw [sum_const_zero]
  exact div_nonneg (mul_nonneg (mul_nonneg nn (price_nn ..))
    (prod_nonneg fun z _ => by unfold _root_.Uniform2752.Heavy.Middle.Contact.Block.rate; positivity))
    (by positivity)

def Columns (H : ↥B → Reference q k j l f → Prop) :=
  B.Nonempty → ∀ h : ↥B → Reference q k j l f,
    (∀ u, Refers k j l N x f u.val (h u) ∧ H u (h u)) →
    ColumnBound s k j l c N d x S v f a (Reference.word k x) B (fun u => (h u).listing) F

theorem from_columns (H : ↥B → Reference q k j l f → Prop) (nn : 0 ≤ F)
    (existsRef : ∀ u : ↥B, ∃ h, Refers k j l N x f u.val h ∧ H u h)
    (cols : Columns k j s l c N d x S v f a B F H) :
    GroupBound v k j l f a (∑ u ∈ B, priceAt s k j l c N d x S u) F := by
  by_cases live : B.Nonempty
  · choose h hh using existsRef
    obtain ⟨u,hu⟩ := live
    let r := h ⟨u,hu⟩
    refine group s k j l c N d x S v f a (Reference.word k x) B
      (fun u => (h u).listing) ?_ F (cols ⟨u,hu⟩ h hh)
    intro z
    rw [← (r.legal z).size,(r.count_eq z).2.2]
    exact card_le_card (Meeting.Forced.sub k r.a r.r z _ _ (r.legal z))
  rw [not_nonempty_iff_eq_empty.mp live,sum_empty]
  exact blank k j l v f a F nn
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.blank
#print axioms MarkerTerms.NearArc.from_columns
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
