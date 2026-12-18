import TrioPrice
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Shared RootIndividual
open Trio (chosen)
open Cert (exactMean)
def secondLaw (n : ℕ) := law n (fun x => x^2)
def lawTrim (n : ℕ) := chosen (exactMean n) (secondLaw n)
theorem lawNN (n : ℕ) : 0 ≤ secondLaw n := umean_nonneg fun _ => sq_nonneg _
private theorem avgSub {A : Type} [Fintype A] (f g : A → ℚ) :
    umean A (fun a => f a - g a) = umean A f - umean A g := by
  unfold umean
  rw [sum_sub_distrib,sub_div]
theorem lawPos {n : ℕ} (hn : n ≤ 18) (nz : n ≠ 0) : 0 < secondLaw n := by
  have ok : ∀ k : Fin 19, k.val ≠ 0 → 0 < exactMean k.val := by decide +kernel
  have pos : 0 < exactMean n := ok ⟨n,by omega⟩ nz
  have a := Cert.actual n (by omega)
  change umean (Fin n → Guard) (fun z => ratio z) = exactMean n at a
  have h := umean_nonneg (A:=Fin n → Guard) (fun z => sq_nonneg (ratio z - exactMean n))
  simp only [sub_sq,umean_add,avgSub,umean_mul_right,umean_mul_left,umean_const,a] at h
  change 0 < umean (Fin n → Guard) (fun z => ratio z ^ 2)
  nlinarith only [h,sq_pos_of_pos pos]

theorem chosenMono {m s x y : ℚ} (hm : 0 ≤ m) (hs : 0 < s) (hx : 0 ≤ x) (hxy : x ≤ y) :
    chosen m s x ≤ chosen m s y := by
  have hd := (repricing .equal).1
  have lo := (Trio.feasible hm hs.le hx).2
  have upper := capChosen (s:=s) hm hx
  conv_rhs => unfold Trio.chosen tilt
  split
  · rw [one_mul]; exact lo.trans hxy
  next h =>
    have hy : 0 < y := by
      rcases (hx.trans hxy).eq_or_lt with e | e
      · subst y; simp at h
      · exact e
    field_simp
    linarith only [upper]

def highSide (z : ℚ) (l : List Trio.Knot) (k n : ℕ) :=
  z * Trio.grid (exactMean n) (z*secondLaw n) l 0 *
  (exactMean k * exactMean n / secondLaw n)
def highPair (z : ℚ) (l : List Trio.Knot) (k n : ℕ) :=
  if k=0 ∨ n=0 then 0 else if k≤n then highSide z l k n else highSide z l n k

theorem sideCeiling {z x : ℚ} {l : List Trio.Knot} {k n : ℕ}
    (hz : 0 ≤ z) (hx : 0 ≤ x) (h : x ≤ z * (l.map Trio.Knot.val).prod)
    (hn : n ≤ 18) (nz : n ≠ 0) : exactFee lawTrim x k n ≤ highSide z l k n := by
  have s := lawPos hn nz
  have low := Trio.feasible (Trio.meanNN k) (lawNN k) hx
  apply le_trans _ (gridPair (Trio.meanNN n) s (Trio.meanNN k) hz l (low.2.trans h))
  have hd := (repricing .equal).1
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (chosenMono (Trio.meanNN n) s hx h) low.1)
      (mul_nonneg (Trio.meanNN k) (Trio.meanNN n))) (by positivity)

theorem pairCeiling {z x : ℚ} {l : List Trio.Knot} {k n : ℕ}
    (hz : 0 ≤ z) (hx : 0 ≤ x) (h : x ≤ z * (l.map Trio.Knot.val).prod)
    (hn : k+n ≤ 18) : exactFee lawTrim x k n ≤ highPair z l k n := by
  unfold highPair
  split
  next a =>
    have e : exactMean 0 = 0 := by decide +kernel
    rcases a with e0|e0 <;> simp only [exactFee,e0,e,mul_zero,zero_mul,zero_div,le_refl]
  next a =>
    split
    · exact sideCeiling hz hx h (by omega) (by omega)
    · rw [show exactFee lawTrim x k n = exactFee lawTrim x n k by unfold exactFee; ring]
      exact sideCeiling hz hx h (by omega) (by omega)

theorem coveredCoin (i : Fin 31) (hi : load i ≤ 18) (p : Phys) (B : Helpers i)
    (R : Matrix (load i)) (z : ℚ) (l : List Trio.Knot) (H : ℕ) (cost : ℚ)
    (hz : 0 ≤ z) (h : joined i B R p ≤ z * (l.map Trio.Knot.val).prod)
    (hh : (contacts i p B).card ≤ H)
    (up : ∀ n ≤ H, coin n (highPair z l) ≤ cost) :
    fullScore i lawTrim p B R ≤ cost := by
  have hx : 0 ≤ joined i B R p := by
    unfold joined
    exact mul_nonneg (div_nonneg (ActiveCert.positive i) (by positivity))
      (prod_nonneg fun _ _ => umean_nonneg fun _ => by split <;> norm_num)
  have he := (contacts i p B).card_le_univ
  rw [Fintype.card_fin] at he
  apply le_trans _ (up _ hh)
  unfold fullScore exactCoin coin
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro n hn
  have t := mem_range.mp hn
  exact mul_le_mul_of_nonneg_left (pairCeiling hz hx h (by omega)) (by positivity)
#print axioms coveredCoin
end
end Short2755.Primary.TrioCross
