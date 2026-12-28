import Uniform2754ChainThreeWordMatrix

/-!
One linear form per labelled draw, with the entire target rank word fixed.
The outputs are constant, active, live and special. For three_grid_words
the special column is zero. For three_grid_pairs the input sequence can
also include scheduled X and Y forms. Evaluate against a continuation
on the three counts, so choosing a singleton indicator extracts a coefficient.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.WordMatrix
open Finset
open scoped Classical
noncomputable section
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

abbrev Tag := Bool × Bool
abbrev Pay := ℕ → ℕ → ℕ → ℕ

def advance (b : Tag) (p : Pay) : Pay :=
  match b with
  | (false,false) => p
  | (false,true) => fun a k h => p (a+1) k h
  | (true,false) => fun a k h => p a (k+1) h
  | (true,true) => fun a k h => p a k (h+1)

def combine (x y : Event ι) : Event ι where
  failed i := x.failed i && y.failed i
  selected i := x.selected i || y.selected i
  mass := x.mass * y.mass

def allowedMass (t : ι → Test) (x : Event ι) :=
  if admitted t x then x.mass else 0

omit [Fintype ι] [DecidableEq ι] in
theorem admitted_combine (t : ι → Test) (x y : Event ι) :
    admitted t (combine x y) ↔ admitted t x ∧ admitted t y := by
  have localTest (u : Test) (a b c d : Bool) :
      allows u (a && b) (c || d) = true ↔
        allows u a c = true ∧ allows u b d = true := by
    obtain ⟨f,z⟩ := u
    cases f <;> cases z <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
  simp only [admitted, combine, localTest, forall_and]

omit [DecidableEq ι] in
theorem allowed_mul (t : ι → Test) (x y : Event ι) :
    allowedMass t (combine x y) = allowedMass t x * allowedMass t y := by
  unfold allowedMass
  simp only [admitted_combine]
  split_ifs <;> first | rfl | tauto | simp

abbrev Form (ι α : Type) := α → Tag × Event ι

def column (t : ι → Test) (f : Form ι α) (b : Tag) :=
  ∑ a, if (f a).1 = b then allowedMass t (f a).2 else 0

omit [DecidableEq ι] in
theorem groupForm (t : ι → Test) (f : Form ι α) (p : Tag → ℕ) :
    (∑ a, allowedMass t (f a).2 * p (f a).1) =
    ∑ b, column t f b * p b := by
  unfold column
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset Tag))]
  simp [ite_mul]

/-- A full labelled history for one coefficient. Keep the underlying
selection and failure masks even if its output fee is zero. -/
def draw : {n : ℕ} → (Fin n → Form ι α) → (Fin n → α) → Pay → Event ι
  | 0, _, _, p => ⟨fun _ => true, fun _ => false, p 0 0 0⟩
  | _+1, f, a, p =>
    combine (f 0 (a 0)).2
      (draw (fun i => f i.succ) (fun i => a i.succ) (advance (f 0 (a 0)).1 p))

/-- Products of the grouped forms. Each recursion uses only four columns. -/
def product (t : ι → Test) : {n : ℕ} → (Fin n → Form ι α) → Pay → ℕ
  | 0, _, p => p 0 0 0
  | _+1, f, p => ∑ b, column t (f 0) b *
      product t (fun i => f i.succ) (advance b p)

omit [DecidableEq ι] in
theorem product_eq (t : ι → Test) {n : ℕ} (f : Fin n → Form ι α) (p : Pay) :
    product t f p = atom (fun a => draw f a p) t := by
  induction n generalizing p with
  | zero =>
    have all (a : Fin 0 → α) : admitted t (draw f a p) := by
      intro i
      simp [draw, allows]
    unfold atom
    rw [Fintype.sum_unique, if_pos (all _)]
    rfl
  | succ n ih =>
    let e : α × (Fin n → α) ≃ (Fin (n+1) → α) := Fin.consEquiv (fun _ => α)
    change _ = ∑ a, allowedMass t (draw f a p)
    rw [← e.sum_comp, Fintype.sum_prod_type, product]
    have hd (x : α) (xs : Fin n → α) :
        draw f (e (x,xs)) p =
          combine (f 0 x).2 (draw (fun i => f i.succ) xs (advance (f 0 x).1 p)) := by
      change draw f (Fin.cons x xs) p = _
      rw [draw]
      simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [hd, allowed_mul, ← mul_sum]
    simp_rw [ih]
    exact (groupForm t (f 0) (fun b =>
      atom (fun a => draw (fun i => f i.succ) a (advance b p)) t)).symm

def accumulate (m : ι → Mode) {n : ℕ} (f : Fin n → Form ι α) (p : Pay) : ℤ :=
  ∑ t, sign m t * (product t f p : ℤ)

theorem accumulate_eq (m : ι → Mode) {n : ℕ} (f : Fin n → Form ι α) (p : Pay) :
    accumulate m f p = (count m (fun a => draw f a p) : ℤ) := by
  unfold accumulate
  simp_rw [product_eq]
  exact signed_eq _ _

/-- Read the coefficient (active, live, special). -/
def atCounts (a k h : ℕ) : Pay := fun b l g =>
  if a = b ∧ k = l ∧ h = g then 1 else 0

omit [DecidableEq ι] in
/-- The dual of one coefficient update. The three-term and two-term
variants are obtained by zeroing unused columns. -/
theorem step {n : ℕ} (t : ι → Test) (f : Fin (n+1) → Form ι α) (p : Pay) :
    let c := column t (f 0)
    let r := product t (fun i : Fin n => f i.succ)
    product t f p =
      c (false,false) * r p +
      c (false,true) * r (fun a k h => p (a+1) k h) +
      c (true,false) * r (fun a k h => p a (k+1) h) +
      c (true,true) * r (fun a k h => p a k (h+1)) := by
  dsimp only
  rw [product, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, advance]
  ac_rfl

variable {ρ : Type} [Fintype ρ]
open ShortPrefix
open _root_.Uniform2754.ChainThree.Quotient

/-- Sum over the entire target word with its multiplicity before rounding. -/
def combined (m : ι → Mode) {n : ℕ} (w : ρ → ℕ)
    (f : ρ → Fin n → Form ι α) (p : Pay) : ℤ :=
  ∑ r, (w r : ℤ) * accumulate m (f r) p

def labelled (m : ι → Mode) {n : ℕ} (w : ρ → ℕ)
    (f : ρ → Fin n → Form ι α) (p : Pay) : ℕ :=
  ∑ r, w r * count m (fun a => draw (f r) a p)

theorem combined_eq (m : ι → Mode) {n : ℕ} (w : ρ → ℕ)
    (f : ρ → Fin n → Form ι α) (p : Pay) :
    combined m w f p = (labelled m w f p : ℤ) := by
  simp only [combined, labelled, accumulate_eq, Nat.cast_sum, Nat.cast_mul]

theorem noEntry (m : ι → Mode) {n : ℕ} (w : ρ → ℕ)
    (f : ρ → Fin n → Form ι α) (p : Pay) (zero : combined m w f p = 0) :
    labelled m w f p = 0 := by
  rw [combined_eq] at zero
  exact_mod_cast zero

/-- Instantiate the ShortPrefix matrix interface with the signed evaluator.
In a short word every output is idle or live. The extra form is the carrier,
including the constant dummy carrier in the first word. -/
theorem shortBounds {S radix den : ℕ} (hS : 0 < S) (hr : 0 < radix) (hd : 0 < den)
    (m : ι → Mode) (w : ρ → ℕ)
    (f : (l a : ℕ) → ρ → Fin (l+a+1) → Form ι α) :
    Bounds S
      (fun l a k => (labelled m w (f l a) (atCounts 0 k 0) : ℚ) /
        (↑(radix * (radix * den)^(l+a+1)) : ℚ))
      (fun l a k => ceilDiv ((combined m w (f l a) (atCounts 0 k 0)).toNat * S)
        (radix * (radix * den)^(l+a+1))) := by
  intro l a k
  dsimp only
  rw [combined_eq, Int.toNat_natCast]
  refine ⟨by positivity, (le_div_iff₀ (by positivity : (0:ℚ) < S)).mpr ?_⟩
  rw [div_mul_eq_mul_div, ← Nat.cast_mul]
  exact div_le_ceilDiv (by positivity)

#print axioms step
#print axioms combined_eq
#print axioms noEntry
#print axioms shortBounds
#print axioms product_eq
#print axioms accumulate_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.WordMatrix
