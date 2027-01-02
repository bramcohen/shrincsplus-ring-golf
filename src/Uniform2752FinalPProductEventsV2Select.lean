import Uniform2752FinalPProductCellCommon
import Uniform2754SmallSelect

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open scoped Classical BigOperators
noncomputable section

/-! ### Section 5: Adjoint Equivalence of `selectionNum` and Older-Count `w` Chord Convexity -/

/-- Structural polynomial evaluator `∑_k p[k] * f (i + k)`. -/
def evalSelList : List ℕ → (ℕ → ℚ) → ℕ → ℚ
  | [], _, _ => 0
  | z :: zs, f, i => (z : ℚ) * f i + evalSelList zs f (i + 1)

private def polyStepAux (a b prev : ℕ) : List ℕ → List ℕ
  | [] => [b * prev]
  | x :: xs => (a * x + b * prev) :: polyStepAux a b x xs

private theorem polyStep_zipWith_aux (a b : ℕ) :
    ∀ (q : List ℕ) (prev : ℕ),
      List.zipWith (· + ·) ((q ++ [0]).map (a * ·)) ((prev :: q).map (b * ·)) =
        polyStepAux a b prev q
  | [], prev => by simp [polyStepAux]
  | x :: xs, prev => by
      simp only [List.cons_append, List.map_cons, List.zipWith_cons_cons, polyStepAux]
      exact congrArg ((a * x + b * prev) :: ·) (polyStep_zipWith_aux a b xs x)

private theorem polyStep_eq_aux (a b : ℕ) (p : List ℕ) :
    CellCommon.polyStep a b p = polyStepAux a b 0 p :=
  polyStep_zipWith_aux a b p 0

private theorem polyStepAux_length (a b : ℕ) :
    ∀ (p : List ℕ) (prev : ℕ), (polyStepAux a b prev p).length = p.length + 1
  | [], _ => rfl
  | _ :: xs, _ => congrArg (· + 1) (polyStepAux_length a b xs _)

theorem polyPow_length (r a b : ℕ) (p : List ℕ) :
    (CellCommon.polyPow r a b p).length = p.length + r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change (CellCommon.polyStep a b (CellCommon.polyPow r a b p)).length = p.length + (r + 1)
      rw [polyStep_eq_aux, polyStepAux_length, ih, Nat.add_assoc]

private theorem polyStepAux_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∀ (p : List ℕ) (prev : ℕ),
      (p ≠ [] ∨ 0 < prev) → (∀ z ∈ p, 0 < z) →
      ∀ z ∈ polyStepAux a b prev p, 0 < z
  | [], prev, hprev, _, z, hz => by
      rcases hprev with hne | hp
      · exact (hne rfl).elim
      · simp only [polyStepAux, List.mem_singleton] at hz
        subst hz
        exact Nat.mul_pos hb hp
  | x :: xs, prev, _, hpos, z, hz => by
      have hx : 0 < x := hpos x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
      simp only [polyStepAux, List.mem_cons] at hz
      rcases hz with rfl | htail
      · have hax : 0 < a * x := Nat.mul_pos ha hx
        omega
      · exact polyStepAux_pos ha hb xs x (Or.inr hx) hxs z htail

theorem polyPow_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (r : ℕ)
    {p : List ℕ} (hne : p ≠ []) (hp : ∀ z ∈ p, 0 < z) :
    (CellCommon.polyPow r a b p) ≠ [] ∧ ∀ z ∈ CellCommon.polyPow r a b p, 0 < z := by
  induction r with
  | zero => exact ⟨hne, hp⟩
  | succ r ih =>
      change (CellCommon.polyStep a b (CellCommon.polyPow r a b p)) ≠ [] ∧
        ∀ z ∈ CellCommon.polyStep a b (CellCommon.polyPow r a b p), 0 < z
      rw [polyStep_eq_aux]
      refine ⟨?_, polyStepAux_pos ha hb _ 0 (Or.inl ih.1) ih.2⟩
      intro hemp
      have hlen := congrArg List.length hemp
      rw [polyStepAux_length, List.length_nil] at hlen
      exact Nat.succ_ne_zero _ hlen

private theorem evalSelList_polyStepAux (a b : ℕ) (f : ℕ → ℚ) :
    ∀ (p : List ℕ) (prev i : ℕ),
      evalSelList (polyStepAux a b prev p) f i =
        (a : ℚ) * evalSelList p f i +
          (b : ℚ) * ((prev : ℚ) * f i + evalSelList p f (i + 1))
  | [], prev, i => by
      simp only [polyStepAux, evalSelList, Nat.cast_mul]
      ring
  | x :: xs, prev, i => by
      simp only [polyStepAux, evalSelList]
      rw [evalSelList_polyStepAux a b f xs x (i + 1)]
      push_cast
      ring

theorem evalSelList_polyStep (a b : ℕ) (p : List ℕ) (f : ℕ → ℚ) (i : ℕ) :
    evalSelList (CellCommon.polyStep a b p) f i =
      (a : ℚ) * evalSelList p f i + (b : ℚ) * evalSelList p f (i + 1) := by
  rw [polyStep_eq_aux, evalSelList_polyStepAux]
  ring

theorem evalSelList_polyPow_div {a : ℕ} (ha : 0 < a) (b r : ℕ)
    (p : List ℕ) (f : ℕ → ℚ) (i : ℕ) :
    evalSelList (CellCommon.polyPow r a b p) f i / ((a : ℚ) ^ r) =
      evalSelList p (Uniform2754.Small.many ((b : ℚ) / (a : ℚ)) r f) i := by
  have haq : (a : ℚ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  induction r generalizing f i with
  | zero =>
      simp [CellCommon.polyPow, Uniform2754.Small.many]
  | succ r ih =>
      change evalSelList (CellCommon.polyStep a b (CellCommon.polyPow r a b p)) f i /
          ((a : ℚ) ^ (r + 1)) = _
      rw [evalSelList_polyStep, pow_succ]
      have hdiv :
          ((a : ℚ) * evalSelList (CellCommon.polyPow r a b p) f i +
            (b : ℚ) * evalSelList (CellCommon.polyPow r a b p) f (i + 1)) /
            ((a : ℚ) ^ r * (a : ℚ)) =
          evalSelList (CellCommon.polyPow r a b p) f i / ((a : ℚ) ^ r) +
            ((b : ℚ) / (a : ℚ)) *
              (evalSelList (CellCommon.polyPow r a b p) f (i + 1) / ((a : ℚ) ^ r)) := by
        field_simp [haq]
      rw [hdiv, ih f i, ih f (i + 1)]
      have hcomm : ∀ (q : List ℕ) (k : ℕ),
          evalSelList q (Uniform2754.Small.many ((b : ℚ) / (a : ℚ)) r f) k +
            ((b : ℚ) / (a : ℚ)) *
              evalSelList q (Uniform2754.Small.many ((b : ℚ) / (a : ℚ)) r f) (k + 1) =
          evalSelList q
            (Uniform2754.Small.addOwner ((b : ℚ) / (a : ℚ))
              (Uniform2754.Small.many ((b : ℚ) / (a : ℚ)) r f)) k := by
        intro q
        induction q with
        | nil => intro _; simp [evalSelList]
        | cons z zs ihq =>
            intro k
            simp only [evalSelList]
            rw [← ihq (k + 1)]
            unfold Uniform2754.Small.addOwner
            ring
      rw [hcomm p i, ← Uniform2754.Small.many_succ]

theorem alphaOf_pos {u j : ℕ} (hu : 1 < u) (hj : 1 ≤ j) :
    0 < (CellCommon.alphaOf u j).1 ∧ 0 < (CellCommon.alphaOf u j).2 := by
  unfold CellCommon.alphaOf
  split_ifs <;> omega

/-- Exact adjoint identity between `CellCommon.selectionNum u j n w` and `Small.many`. -/
theorem evalSelList_selectionNum_div {u j : ℕ} (hu : 1 < u) (hj : 1 ≤ j)
    (n w : ℕ) (f : ℕ → ℚ) :
    let selP := CellCommon.selectionNum u j n w
    let ad := CellCommon.alphaOf u j
    evalSelList selP.1 f 0 / (selP.2 : ℚ) =
      Uniform2754.Small.many 2 w
        (Uniform2754.Small.many ((ad.1 : ℚ) / (ad.2 : ℚ)) (n - w) f) 0 := by
  obtain ⟨_, haDen⟩ := alphaOf_pos hu hj
  dsimp only [CellCommon.selectionNum]
  rw [Nat.cast_pow, evalSelList_polyPow_div haDen]
  have h1 := evalSelList_polyPow_div (by norm_num : 0 < 1) 2 w [1]
    (Uniform2754.Small.many (((CellCommon.alphaOf u j).1 : ℚ) /
      ((CellCommon.alphaOf u j).2 : ℚ)) (n - w) f) 0
  simp only [Nat.cast_one, one_pow, div_one, evalSelList, one_mul, add_zero] at h1
  exact h1

theorem selectionNum_length_pos {u j : ℕ} (hu : 1 < u) (hj : 1 ≤ j)
    {n w : ℕ} (hw : w ≤ n) :
    (CellCommon.selectionNum u j n w).1.length = n + 1 ∧
      ∀ z ∈ (CellCommon.selectionNum u j n w).1, 0 < z := by
  obtain ⟨haNum, haDen⟩ := alphaOf_pos hu hj
  unfold CellCommon.selectionNum
  have hlen :
      (CellCommon.polyPow (n - w) (CellCommon.alphaOf u j).2 (CellCommon.alphaOf u j).1
        (CellCommon.polyPow w 1 2 [1])).length = n + 1 := by
    rw [polyPow_length, polyPow_length]
    change 1 + w + (n - w) = n + 1
    omega
  have hp1 := polyPow_pos (by norm_num : 0 < 1) (by norm_num : 0 < 2) w
    (by simp : ([1] : List ℕ) ≠ [])
    (fun z hz => by simp only [List.mem_singleton] at hz; omega)
  have hp2 := polyPow_pos haDen haNum (n - w) hp1.1 hp1.2
  exact ⟨hlen, hp2.2⟩


end
end Uniform2754.ChainDetailed.Product
