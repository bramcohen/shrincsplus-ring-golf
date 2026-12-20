import Uniform2754HighSourceOrderedEventOrdEarlyRounded
import Uniform2754HighSourceOrderedEventOrdEarlyLetter

/-! Optional and forced transitions at the integer scale. For the
last block, reading an unmarked root and ending vacant accepts only
the vacant and continued states at its predecessor. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open RunChain
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

def skip (k β w : ℕ) : Scan.Counts := fun i j =>
  if j = 0 then if i = 1 then 0 else k
  else if i = 0 then if j = 1 then w else 0
  else if j = 2 then Table.rounded k β w else 0

def hit (k β : ℕ) : Scan.Counts := fun i j =>
  if j = 0 then 0
  else if i = 0 then if j = 1 then k else 0
  else if j = 2 then β else 0

variable {k β w t : ℕ} {b : ℕ → ℚ} {r : Pin → ℝ} {A : Finset Pin} {x : Site}

theorem skip_bound (hk : 0 < k) (hr : 0 ≤ r (t,x)) (hx : (t,x) ∉ A)
    (hb : (1 + (b t : ℝ)) * k ≤ (β : ℝ)) (hw : r (t,x) * k ≤ (w : ℝ)) :
    Scan.scaled k (matrix b r A t x) (skip k β w) := by
  have hv := Scan.mul_upper hk hr hb hw
  intro i j
  simp only [matrix,siteCost,letter,skip,hx,or_false]
  split_ifs <;> simp_all

theorem hit_bound (hx : (t,x) ∈ A) (hb : (1 + (b t : ℝ)) * k ≤ (β : ℝ)) :
    Scan.scaled k (matrix b r A t x) (hit k β) := by
  intro i j
  simp only [matrix,siteCost,letter,hit,hx,or_true,if_true]
  split_ifs <;> simp_all

theorem suffix_bound {l : List Site} {v : Scan.Counts} (hx : (t,x) ∉ A)
    (hv : Scan.scaled k (Scan.product (matrix b r A t) l) v) (i : Scan.State) :
    Scan.product (matrix b r A t) (l ++ [x]) i 0 * k ≤ ((v i 0 + v i 2 : ℕ) : ℝ) := by
  rw [Scan.append,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Scan.single_product,matrix,letter,hx,or_false,if_true,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  have h := add_le_add (hv i 0) (hv i 2)
  simpa [matrix,letter,hx,add_mul] using h

def gap (k β : ℕ) (raw : Site → ℕ) (l : List Site) : Scan.Counts :=
  l.foldl (fun a x => Scan.mm k a (skip k β (raw x))) (Scan.eye k)

def block (k β : ℕ) (raw : Site → ℕ) (l : List Site) (x : Site) (forced : Bool) :=
  Scan.mm k (gap k β raw l) (if forced then hit k β else skip k β (raw x))

variable {raw : Site → ℕ} {l : List Site}

theorem gap_bound (hk : 0 < k) (hn : ∀ i, 0 ≤ b i) (hr : ∀ p, 0 ≤ r p)
    (hb : (1 + (b t : ℝ)) * k ≤ (β : ℝ)) (hw : ∀ y, r (t,y) * k ≤ (raw y : ℝ))
    (hl : ∀ y ∈ l, (t,y) ∉ A) :
    Scan.scaled k (Scan.product (matrix b r A t) l) (gap k β raw l) :=
  Scan.fold_scaled (M := fun y => skip k β (raw y)) hk (matrix_nn hn hr) l
    (fun y hy => skip_bound hk (hr _) (hl y hy) hb (hw y))

theorem block_bound (hk : 0 < k) (hn : ∀ i, 0 ≤ b i) (hr : ∀ p, 0 ≤ r p)
    (hb : (1 + (b t : ℝ)) * k ≤ (β : ℝ)) (hw : ∀ y, r (t,y) * k ≤ (raw y : ℝ))
    (hl : ∀ y ∈ l, (t,y) ∉ A) (x : Site) :
    Scan.scaled k (Scan.product (matrix b r A t) (l ++ [x]))
      (block k β raw l x (decide ((t,x) ∈ A))) := by
  apply Scan.extend_scaled hk (matrix_nn hn hr) (gap_bound hk hn hr hb hw hl)
  by_cases h : (t,x) ∈ A
  · simpa [h] using hit_bound h hb (r := r)
  simpa [h] using skip_bound hk (hr _) h hb (hw x)

#print axioms block_bound
#print axioms skip_bound
#print axioms hit_bound
#print axioms suffix_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
