import Uniform2754HighSourceOrderedEventOrdSliceStep
/-!
The root-facing factor absorbed into the site activities (danieljperry-c1).  DRAFT, UNTESTED upstream (type-checked
against a local stub of the imported definitions).  No `sorry`.  Additive, new names.

`xiFac Xi At x`      : `Xi` if `cc x ∈ At`, else `1`.
`xiW_le_prod_xiFac`  : `xiW Xi S At ≤ ∏ x ∈ S, xiFac Xi At x` for `1 ≤ Xi` (the slice factor is paid at most once, the
                       product pays it at every root-facing site of the slice).
`pureZ u a nxt`      : the gas without the slice factor: `∑ over admissible S', u ^ (number of runs) * ∏ a x`.
`gasZ_le_pureZ`      : `gasZ u Xi a At nxt ≤ pureZ u (fun x => a x * xiFac Xi At x) nxt`.
ROUTE NOTE (primary 001514Z): the per-site inflation `xiW_le_prod_xiFac` / `gasZ_le_pureZ` is OFF the route for the upper side
(it loses a factor of about 100 numerically); the upper side uses Amine's once-only flag decomposition (OrdFirstOcc).  The file
stays for `pureZ`, `one_le_prodR` and the lower-side files that import it.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The root-facing factor spread over the sites: `Xi` at a site whose chain value lies in `At`, `1` elsewhere. -/
def xiFac (Xi : ℝ) (At : Finset (ZMod 2049)) (x : Site) : ℝ := if cc x ∈ At then Xi else 1

theorem one_le_xiFac {Xi : ℝ} (hXi : 1 ≤ Xi) (At : Finset (ZMod 2049)) (x : Site) : 1 ≤ xiFac Xi At x := by
  unfold xiFac; split_ifs <;> linarith

theorem one_le_prodR {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl h

/-- The slice factor `Xi ^ [S meets At]` is at most the product of the per-site factors (`1 ≤ Xi`). -/
theorem xiW_le_prod_xiFac {Xi : ℝ} (hXi : 1 ≤ Xi) (S : Finset Site) (At : Finset (ZMod 2049)) :
    xiW Xi S At ≤ ∏ x ∈ S, xiFac Xi At x := by
  unfold xiW xiInd
  by_cases h : Meet S At
  · obtain ⟨x, hx, hcx⟩ := h
    have hmeet : Meet S At := ⟨x, hx, hcx⟩
    simp only [hmeet, ↓reduceIte, pow_one]
    rw [← Finset.mul_prod_erase S _ hx]
    have h1 : xiFac Xi At x = Xi := by simp [xiFac, hcx]
    rw [h1]
    have h2 := one_le_prodR (S.erase x) (xiFac Xi At) fun i _ => one_le_xiFac hXi At i
    nlinarith
  · simp only [h, ↓reduceIte, pow_zero]
    exact one_le_prodR S _ fun i _ => one_le_xiFac hXi At i

/-- The pure gas: no slice factor, the activities carry everything. -/
def pureZ (u : ℝ) (a : Site → ℝ) (nxt : RunStruct) : ℝ :=
  ∑ S' : Finset Site, match nxt S' with
    | none => 0
    | some l => u ^ l.length * ∏ x ∈ S', a x

theorem gasWt_le_pure {u Xi : ℝ} (hu : 0 ≤ u) (hXi : 1 ≤ Xi) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x)
    (At : Finset (ZMod 2049)) (S' : Finset Site) (l : List ℕ) :
    gasWt u Xi a At S' l ≤ u ^ l.length * ∏ x ∈ S', (a x * xiFac Xi At x) := by
  unfold gasWt
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (xiW_le_prod_xiFac hXi S' At) ?_
  exact mul_nonneg (pow_nonneg hu _) (Finset.prod_nonneg fun x _ => ha x)

/-- `Z(S) <= pureZ` with the activities inflated by `Xi` on the four root-facing sites. -/
theorem gasZ_le_pureZ {u Xi : ℝ} (hu : 0 ≤ u) (hXi : 1 ≤ Xi) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x)
    (At : Finset (ZMod 2049)) (nxt : RunStruct) :
    gasZ u Xi a At nxt ≤ pureZ u (fun x => a x * xiFac Xi At x) nxt := by
  unfold gasZ pureZ
  refine Finset.sum_le_sum fun S' _ => ?_
  cases nxt S' with
  | none => simp
  | some l => simpa using gasWt_le_pure hu hXi ha At S' l

#print axioms xiW_le_prod_xiFac
#print axioms gasZ_le_pureZ
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
