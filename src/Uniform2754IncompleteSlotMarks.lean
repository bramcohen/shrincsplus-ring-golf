import Uniform2754IncompleteSolveCert
/-!
`marks` from a certified root (judeallred-f1, CH40b).

A root of the slot recursion is a node `(need, q)` of the level-0 tree of a certificate.  When its
score is below one, `marks` returns the polynomial of `solve` there, and the stored table decodes
to it: the coefficients are natural numbers over `sig q l` packed at `X`, and the stored bound `M`
below `X` makes every coefficient a digit of the packed number in base `X` (`digit`, from
`IncompleteKronecker.kron_coeff`).

* `rootPoly`: the polynomial decoded from a table.
* `markVal`, `markOk`: the value of `marks` read from an entry, and the Boolean side condition.
* `marks_eq`: `marks` equals `markVal` of the entry the certificate holds for its root.
-/
namespace Uniform2754.IncompleteSlotMarks

open Finset Polynomial IncompleteSlots IncompletePoly2 IncompleteWordEval IncompleteSolveEval
  IncompleteSolveCert IncompleteKronecker

/-- **Digits.**  With every coefficient below `x`, digit `i` in base `x` of `Σ_{l < n} a_l x^l` is
`a_i`. -/
theorem digit (a : ℕ → ℕ) (n x : ℕ) (h : ∀ l, a l < x) (i : ℕ) (hi : i < n) :
    (∑ l ∈ range n, a l * x ^ l) / x ^ i % x = a i := by
  let P : ℕ[X] := ∑ l ∈ range n, C (a l) * X ^ l
  have hc : ∀ j, P.coeff j = if j < n then a j else 0 := by
    intro j
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    simp [mem_range]
  have he : P.eval x = ∑ l ∈ range n, a l * x ^ l := by
    simp [P, eval_finsetSum]
  have hx : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (h 0)
  rw [← he, kron_coeff x P (fun j => by rw [hc]; split_ifs; exacts [h j, hx]) i, hc, if_pos hi]

/-- The polynomial decoded from a root table at `q` names. -/
def rootPoly (pp : Par) (q : ℕ) (P : P2) : SPoly := fun j l e =>
  if l ≤ q then ((look P j e / pp.X ^ l % pp.X : ℕ) : ℚ≥0) / sig pp q l else 0

theorem root_decode (pp : Par) (ws : List Weight) (v : ℤ) (q : ℕ) (x : Entry) (hx : Rep pp ws v q x)
    (P : P2) (M : ℕ) (hU : x.U = some (P, M)) (hM : M < pp.X) : (solve pp.pen ws v q).1 = rootPoly pp q P := by
  obtain ⟨A, ⟨hA, hsupp⟩, hP, hle⟩ := hx.2 P M hU
  funext j l e
  rw [hA, rootPoly]
  split_ifs with hl
  · rw [hP, digit (fun l => A j l e) (q + 1) pp.X (fun l => lt_of_le_of_lt (hle _ _ _) hM) l (by omega)]
  · rw [hsupp j l e (by omega), Nat.cast_zero, zero_div]

/-- The value of `marks` read from the entry of its root. -/
def markVal (pp : Par) (q : ℕ) (x : Entry) : Option SPoly :=
  if x.N < Dn pp q then some (rootPoly pp q (x.U.getD ([], 0)).1) else none

/-- The side condition: below score one the entry has its table and a bound below `X`. -/
def markOk (pp : Par) (q : ℕ) (x : Entry) : Bool :=
  !decide (x.N < Dn pp q) || match x.U with
    | some U => decide (U.2 < pp.X)
    | none => false

/-- **`marks` from a certificate.**  If the level-0 tree `T` represents `solve` on the classes of
the slot, the entry of its root `(need, q)` gives `marks`. -/
theorem marks_eq (capf : ℕ → ℕ → ℕ → ℕ) (inner : Bool) (i t q p : ℕ) (pp : Par) (hL : 0 < pp.Lv)
    (T : Tree) (J need : ℕ) (tail : ℤ) (hsh : shape capf inner i t q p = (J, (need : ℤ), tail))
    (hneed : 0 < need) (hT : LevelRep pp (classes inner i J tail) T) (x : Entry)
    (hx : lookup T need q = some x) (hok : markOk pp q x = true) :
    marks capf pp.pen inner i t q p = markVal pp q x := by
  have hr := hT need q x hneed hx
  unfold marks markVal
  rw [hsh]
  dsimp only
  rw [if_neg (by omega), hr.1]
  have hD := Dn_pos pp hL q
  by_cases hN : x.N < Dn pp q
  · rw [if_neg (by rw [not_le, div_lt_one (by positivity)]; exact_mod_cast hN), if_pos hN]
    simp only [markOk, hN, decide_true, Bool.not_true, Bool.false_or] at hok
    cases hU : x.U with
    | none => rw [hU] at hok; cases hok
    | some U =>
      rw [hU] at hok
      simp only [decide_eq_true_eq] at hok
      rw [Option.getD_some, root_decode pp _ _ q x hr U.1 U.2 (by rw [hU]) hok]
  · rw [if_pos (by rw [one_le_div (by positivity)]; exact_mod_cast Nat.le_of_not_lt hN), if_neg hN]

#print axioms marks_eq

end Uniform2754.IncompleteSlotMarks
