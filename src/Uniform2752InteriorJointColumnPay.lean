import Uniform2752InteriorJointColumns

/-! JointColumns2752. Recover the full guard allowance from accepted tags. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
variable {k : Fin 3} {q : ℕ} {c : Case} {u : Trace11}

def columnPrice (k : Fin 3) (q : ℕ) (u : Trace11) (g : ℕ → ℚ) (o : Offsets) (P : ℚ) :=
  ((16*2^k.val-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) * (g (finalState u).2.1.val)^o.1.val *
    2^200 * P / (1020^(1+(finalState u).2.2.1.val+o.1.val) * 2048^o.1.val)

theorem sumColumnPrice (k : Fin 3) (q : ℕ) (u : Trace11) (g : ℕ → ℚ) (o : Offsets) (P : ℚ) :
    (∑ t : Columns (finalState u).2.2.1.val o,
      (accepts o t : ℚ) * columnPrice k q u g o P / (o.1.val.factorial : ℚ)) =
    allowance k q u g o * P := by
  rw [← Finset.sum_div,← Finset.sum_mul,← Nat.cast_sum,sumAccepts]
  unfold columnPrice allowance guardCost guardUnit
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem divideDraw (k : Fin 3) (f : Draw q) (d : ℚ) :
    normalized k (fun a r => f a r / d) = normalized k f / d := by
  have lin {X : Type} [Fintype X] (h : X → ℚ) :
      avg (fun x => h x / d) = avg h / d := by
    unfold avg
    rw [← Finset.sum_div]
    ring
  unfold normalized
  simp_rw [lin]
  ring

theorem scoreBinary {X : Type} (m : X → ℕ) (l : List X) (i : ℕ) :
    score m i l = 0 ∨ score m i l = 1 := by
  induction l generalizing i with
  | nil => rw [score]; split <;> simp
  | cons x l ih =>
    rw [score]
    split
    · exact Or.inl rfl
    · exact ih _

def PerColumn (S : Source k q) (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (g : ℕ → ℚ) (P : ℚ) :=
  ∀ t, accepts z.2 t = 1 → normalized k (columnDraw S c u z t) ≤ columnPrice k q u g z.2 P

theorem priceColumns {S : Source k q} {z : Finset (Fin q) × Offsets} {g : ℕ → ℚ} {P : ℚ}
    (test : PerColumn S c u z g P) :
    massAt S c u z ≤ allowance k q u g z.2 * P := by
  rw [← sumColumnPrice]
  unfold massAt
  refine normalized_cover (g := fun t a r =>
    columnDraw S c u z t a r / (z.2.1.val.factorial : ℚ))
    (fun a r => (columnSplit S c u z a r).le) ?_
  intro t _
  rw [divideDraw]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have binary : accepts z.2 t = 0 ∨ accepts z.2 t = 1 := scoreBinary _ _ _
  rcases binary with e|e
  · rw [rejectedColumn S c u z t (by omega),e,Nat.cast_zero,zero_mul]
  · rw [e,Nat.cast_one,one_mul]
    exact test t e

theorem columnQuote {S : Source k q} {g : ℕ → ℚ} {w : Weight}
    (nn : ∀ i, 0 ≤ rowPrice k q u g w i)
    (test : ∀ z ∈ cells q u, PerColumn S c u z g (∏ i, rowPrice k q u g w i)) :
    ScalarQuote S c u g w := by
  refine ⟨nn,fun initial hi o => ?_⟩
  exact priceColumns (test (initial,o) (mem_product.mpr ⟨hi,mem_univ _⟩))

#print axioms sumColumnPrice
#print axioms divideDraw
#print axioms scoreBinary
#print axioms priceColumns
#print axioms columnQuote
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
