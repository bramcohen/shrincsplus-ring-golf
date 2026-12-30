import Uniform2752InteriorBandHeadFinish
import Uniform2752InteriorBandRank

/-! InteriorHistory2752 §5. Impossible destinations have no incoming
excess. The distinguished quote need only pay attainable heads. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}

def prune (M : Model ι ρ) (live : ι → Prop) : Model ι ρ :=
  { M with δ := fun x y => if live y then M.δ x y else 0 }

theorem Hyp.prune (h : M.Hyp H P) (live : ι → Prop) :
    (M.prune live).Hyp H P := by
  refine ⟨h.B0,h.κ0,?_,h.a0,h.Y0,h.mon,h.sel⟩
  intro x y
  change 0 ≤ if live y then M.δ x y else 0
  split
  · exact h.δ0 _ _
  · exact le_rfl

theorem prune_delta (live : ι → Prop) (t : ρ) (y : ι) :
    (M.prune live).Δ t y = if live y then M.Δ t y else 0 := by
  by_cases hy : live y <;> simp [Δ,sitesOf,prune,hy]

def cutQuote (live win : ι → Prop) (d : ι → ℚ) (y : ι) :=
  if live y ∧ win y then d y else 0

/-- Isolate the finite sum in the payment theorem. -/
def RankedFee (M : Model ι ρ) (v : ρ) (R : Finset ρ) (r fee : ℚ) (d : ι → ℚ) :=
  ∀ c, M.ok R c → ∀ K ⊆ M.nonheads R c,
    ∑ cv ∈ univ.filter (M.compat v R c) with heads (M.nonheads R c) cv = K,
      M.κ v cv.1 * falling r M.B cv.1.card * ∏ y ∈ K, M.edge (cv.2 y) y ≤
      fee * ∏ y ∈ K, d y / M.B

theorem RankedFee.cut {R : Finset ρ} {r fee : ℚ} {d : ι → ℚ}
    (pay : M.RankedFee v R r fee d) (live win : ι → Prop)
    (window : ∀ m ∈ M.Mon v, ∀ x ∈ m, ∀ y, ¬win y → M.δ x y = 0) :
    (M.prune live).RankedFee v R r fee (cutQuote live win d) := by
  intro c ok K sub
  by_cases all : ∀ y ∈ K, live y ∧ win y
  · refine le_trans (le_of_eq ?_) ((pay c ok K sub).trans (le_of_eq ?_))
    · refine sum_congr rfl fun cv _ => ?_
      have eq : (∏ y ∈ K, (M.prune live).edge (cv.2 y) y) =
          ∏ y ∈ K, M.edge (cv.2 y) y := by
        refine prod_congr rfl fun y hy => ?_
        cases e : cv.2 y <;> simp [edge,prune,(all y hy).1]
      rw [eq]
      rfl
    · exact congrArg (fee * ·) (prod_congr rfl fun y hy => by
        simp [cutQuote,all y hy,prune])
  push Not at all
  obtain ⟨y,hy,bad⟩ := all
  have cut : cutQuote live win d y = 0 := if_neg (fun h => bad h.1 h.2)
  rw [prod_eq_zero hy (by rw [cut,zero_div]),mul_zero]
  apply le_of_eq
  refine sum_eq_zero fun cv mem => ?_
  obtain ⟨mem,eq⟩ := mem_filter.mp mem
  have compat := (mem_filter.mp mem).2
  have head : cv.2 y ≠ none := (mem_filter.mp (eq.symm ▸ hy :
      y ∈ heads ((M.prune live).nonheads R c) cv)).2
  have zero : (M.prune live).edge (cv.2 y) y = 0 := by
    cases he : cv.2 y with
    | none => exact (head he).elim
    | some x =>
      have hx := (compat.1.2.1 y x he).1
      by_cases ly : live y
      · simp [edge,prune,ly,window _ compat.1.1 x hx y (bad ly)]
      · simp [edge,prune,ly]
  rw [prod_eq_zero hy zero,mul_zero]

#print axioms Hyp.prune
#print axioms prune_delta
#print axioms RankedFee.cut
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
