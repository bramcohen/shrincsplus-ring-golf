import Uniform2754IncompletePrefixOutlineCover
import Uniform2754IncompletePrefixOutlinePrice
import Uniform2754IncompletePrefixMixedColumns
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
namespace Stem.Layout
variable {h c : ℕ} {S : Finset Outline} {s : Finset Spot}
    {P : _root_.Uniform2754.IncompleteRows.Primary}

structure OutlineInvoice (S : Finset Outline) (q L h c : ℕ)
    (P : _root_.Uniform2754.IncompleteRows.Primary) where
  a : Outline → ℚ
  w : Outline → ℕ → ℚ
  nn : ∀ o ∈ S, 0 ≤ a o
  pos : ∀ o ∈ S, ∀ e ∈ range (q+1-c), 0 ≤ w o e
  scalar : ∑ o ∈ S, a o ≤ (P.scalar : ℚ)
  degree : ∀ e ∈ range (q+1-c), ∑ o ∈ S, w o e ≤ (P.degree e : ℚ)
  prices : ∀ o ∈ S, ∃ b : ℕ → Spot → ℚ, (∀ r z, 0 ≤ b r z) ∧
    ((∀ e ∈ range (q+1-c), degreeCost L h c b o e ≤ w o e) ∨
      scalarCost L h c b P.p o ≤ a o)

theorem OutlineInvoice.invoices (inv : OutlineInvoice S q L h c P) (ok : Covers j k L q S)
    (sub : s ⊆ slotsHere L h) (card : s.card = c) : Invoices j k L q s P := by
  subst c
  refine ⟨inv.a,inv.w,(ok.bound inv.nn).trans inv.scalar,?_,?_⟩
  · intro e he
    exact (ok.bound (fun o ho => inv.pos o ho e he)).trans (inv.degree e he)
  intro d
  obtain ⟨b,nn,prices⟩ := inv.prices _ (ok d)
  rcases prices with degree|scalar
  · exact Or.inl ⟨inv.nn _ (ok d),fromDegree d sub b nn _ degree⟩
  exact Or.inr ⟨inv.pos _ (ok d),fromScalar d sub b nn _ _ scalar⟩

#print axioms OutlineInvoice.invoices
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
