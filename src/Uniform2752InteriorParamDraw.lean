import Uniform2752InteriorParamSweep
import Uniform2752InteriorParamSlice
import Uniform2752InteriorHistoryProduct

/-! Independent vector words and disjoint bit intervals pay a history.
See InteriorSeeded2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch RootElim Law PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
variable {k : Fin 3} {q : ℕ}

inductive TapePrice (k : Fin 3) (g : Draw q) (price : ℚ) : Prop where
  | intervals {T : Fin 11 → Type} [∀ i, Fintype (T i)] {R : Type} [Fintype R]
      (label : Outside k q → ∀ i, T i → Fin q)
      (inj : ∀ o i, Function.Injective (label o i))
      (test : ∀ i, Digit i → (T i → Digit i) → ℚ)
      (nn : ∀ i t v, 0 ≤ test i t v) (rest : Outside k q → ℚ)
      (vectors : ∀ o a r, Function.uncurry g ((splitAll k q).symm (o,a,r)) ≤
        (∏ i, test i (r i) (fun x => a (label o i x) i)) * rest o)
      (D : Intervals R (Fin q) 45)
      (w : GuardData k q → ∀ i, Bits (D.len i) → ℚ) (C : GuardData k q → ℚ)
      (turns : OriginalCover D rest w C)
      (h : Fin q → Fin (Event.width k) → ℚ) (K : Columns k q → ℚ)
      (owners : ∀ r, afterWords D w C r ≤ (∏ l, h l (r.1 l).1) * K (splitOwners k q r).2)
      (factors : (((∏ l, avg (h l)) * avg K) *
        ∏ i, avg (fun v : T i → Digit i => avg (fun t => test i t v))) *
          ((16 * 2^k.val : ℚ)^q * 2^200) ≤ price)

theorem TapePrice.bound {g : Draw q} {price : ℚ} (a : TapePrice k g price) :
    normalized k g ≤ price := by
  cases a with
  | intervals label inj test nn rest vectors D w C turns h K owners factors =>
    exact (mul_le_mul_of_nonneg_right
      (positive_product label inj test nn g rest vectors D w C turns h K owners)
      (show (0 : ℚ) ≤ (16 * 2^k.val : ℚ)^q * 2^200 by positivity)).trans factors

theorem pricedSlice {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {H : ρ → ℚ} {P b : ι → ℚ}
    (D : M.Histories I Ω Λ) (fallback : Λ) (p : Ω → ι → ℚ)
    (f : Draw q) (g : Ω → Draw q) (common : ℚ) (nn : 0 ≤ common)
    (cover : ∀ a r, f a r ≤ ∑ x ∈ D.W, g x a r)
    (tapes : ∀ x ∈ D.W, TapePrice k (g x) (common *
      ((∏ t ∈ I, M.κ t ((D.plan x).terms t)) * ∏ y ∈ (D.plan x).present, p x y)))
    (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y) (geom : D.Geometry b)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y) :
    TokenSlice k f (common * M.total I b) :=
  .ofRecords D fallback p g common (M.total I b) nn cover
    (fun x hx => (tapes x hx).bound) h b0 geom hit le_rfl le_rfl

#print axioms TapePrice.bound
#print axioms pricedSlice
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
