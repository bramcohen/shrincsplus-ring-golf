import Integrated
namespace Short2755.Primary.Pooled
open Windows Credit
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000

def selectM (w : Row) := (part true w).m/12
def restM (w : Row) := (part false w).m
def restCost (w : Row) := (part false w).h + (part false w).v/(372/100) +
  light .single * (part false w).l

theorem activeCaps (w : Row) (hw : w ∈ tightTable) :
    selectM w + restM w ≤ (t w).m ∧
    (3095/10000)*selectM w + restCost w ≤ cap w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

-- Three sufficient tests for the selected 31 cells. Each is independent.
theorem activeTest {xs : List Atom} {B : ℚ} (hm : E xs id ≤ B)
    (proof : E xs psi ≤ (3095/10000)*B ∨
       E xs excess ≤ (227/1000)*B ∨ E xs (fun x => x^2) ≤ (115/100)*B) :
    E xs psi ≤ (3095/10000)*B := by
  obtain ⟨hz,h1,_,_,h4⟩ := pooled xs
  rcases proof with h|h|h
  · exact h
  · linarith
  · have h2 : ∀ ys : List Atom, E ys psi ≤ E ys (fun x => x^2)/(372/100) := by
      intro ys
      induction ys with
      | nil => norm_num [E]
      | cons a ys ih =>
        simp only [E,List.map_cons,List.sum_cons] at *
        linarith only [ih, mul_le_mul_of_nonneg_left (optimal a.x a.x le_rfl) a.hw]
    linarith [h2 xs]

theorem join {w : Row} (hw : w ∈ tightTable) {xs ys : List Atom}
    (hm : E xs id ≤ selectM w)
    (proof : E xs psi ≤ (3095/10000)*selectM w ∨
       E xs excess ≤ (227/1000)*selectM w ∨ E xs (fun x => x^2) ≤ (115/100)*selectM w)
    (hm' : E ys id ≤ restM w) (hp' : E ys psi ≤ restCost w) :
    E (xs ++ ys) id ≤ (t w).m ∧ E (xs ++ ys) psi ≤ cap w := by
  obtain ⟨hm0,hp0⟩ := activeCaps w hw
  have ha : ∀ f, E (xs ++ ys) f = E xs f + E ys f := by
    intro f; simp only [E,List.map_append,List.sum_append]
  rw [ha,ha]
  exact ⟨(add_le_add hm hm').trans hm0,
    (add_le_add (activeTest hm proof) hp').trans hp0⟩

-- Nonnegative excess under the original split can also pay for the new
-- pooled price in the inactive band, because clipping minimizes the price.
theorem oldSplit (xs : List Atom) (lt : Atom → ℚ) (ok : ∀ a, lt a ≤ a.x) :
    E xs psi ≤ (xs.map fun a => a.mass * (a.x-lt a+(lt a)^2/(372/100))).sum := by
  induction xs with
  | nil => simp [E]
  | cons a xs ih =>
    simp only [E,List.map_cons,List.sum_cons] at *
    exact add_le_add (mul_le_mul_of_nonneg_left (optimal _ _ (ok a)) a.hw) ih

#print axioms join
end Short2755.Primary.Pooled
