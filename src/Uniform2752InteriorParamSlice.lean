import Uniform2752InteriorParamAmount
import Uniform2752InteriorHistoryCertificate

/-! The site type, order and alphabets may vary from slice to slice.
Only the normalized draw and final cost escape the local certificate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch RootElim InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
variable {k : Fin 3} {q : ℕ}

inductive TokenSlice (k : Fin 3) (f : Draw q) (cost : ℚ) : Prop where
  | ofRecords {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
      {M : Model ι ρ} {I : Finset ρ} {H : ρ → ℚ} {P b : ι → ℚ}
      (D : M.Histories I Ω Λ) (fallback : Λ) (p : Ω → ι → ℚ)
      (g : Ω → Draw q) (common cap : ℚ) (nn : 0 ≤ common)
      (cover : ∀ a r, f a r ≤ ∑ x ∈ D.W, g x a r)
      (positive : ∀ x ∈ D.W, normalized k (g x) ≤ common *
        ((∏ t ∈ I, M.κ t ((D.plan x).terms t)) * ∏ y ∈ (D.plan x).present, p x y))
      (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y) (geom : D.Geometry b)
      (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
        0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y)
      (budget : M.total I b ≤ cap) (price : common * cap ≤ cost)

theorem TokenSlice.bound {f : Draw q} {cost : ℚ} (s : TokenSlice k f cost) :
    normalized k f ≤ cost := by
  cases s with
  | ofRecords D fallback p g common cap nn cover positive h b0 geom hit budget price =>
    exact (slice_bound D p g f common cap nn cover positive
      (D.paid fallback h b0 geom p hit budget)).trans price

structure TokenRows (F : Family k q) (c : Case) (g : Program State)
    (u : Program.Trace State 11) (B : Fin 11 → Type) [∀ i, Fintype (B i)] (X : Type) where
  code : Desc k q → Bucket q → Ticket → ∀ i, B i
  w : ∀ i, B i → ℚ
  pos : ∀ i t, 0 ≤ w i t
  localBound : ∀ i, ∑ t, w i t ≤ rowWeight u g i
  active : (∀ i, B i) → Finset X
  draw : (∀ i, B i) → X → Draw q
  cost : (∀ i, B i) → X → ℚ
  cover : ∀ z a r, parts F c u code z a r ≤ ∑ x ∈ active z, draw z x a r
  records : ∀ z, ∀ x ∈ active z, TokenSlice k (draw z x) (cost z x)
  outerCost : ∀ z, ∑ x ∈ active z, cost z x ≤
    (g.init u.1 * g.guard (vert u.1 u.2 (Fin.last 11))) * ∏ i, w i (z i)

def TokenRows.toSlices {F : Family k q} {c : Case} {g : Program State}
    {u : Program.Trace State 11} {B : Fin 11 → Type} [∀ i, Fintype (B i)] {X : Type}
    (r : TokenRows F c g u B X) : Slices F c g u B X :=
  ⟨r.code,r.w,r.pos,r.localBound,r.active,r.draw,r.cost,r.cover,
    fun z x hx => (r.records z x hx).bound,r.outerCost⟩

#print axioms TokenSlice.bound
#print axioms TokenRows.toSlices
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
