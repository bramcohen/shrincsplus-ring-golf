import Uniform2754OutsideTripleSharp
import Uniform2754OutsideTripleSharpCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
noncomputable section
open Finset
set_option maxHeartbeats 1800000

theorem sharpPos (q d r : ℕ) : 0 ≤ sharpFee q d r := by
  exact mul_nonneg (mul_nonneg (by positivity) (Fpos ..).le) (Gpos ..).le

theorem collectSharp {q : ℕ} (hq : 0 < q) {I : Type} [DecidableEq I] (S : Finset I)
    (d r : I → ℕ) :
    (∏ i ∈ S,sharpFee q (d i) (r i)) ≤ sharpFee q (∑ i ∈ S,d i) (∑ i ∈ S,r i) := by
  simp only [sharpFee,headFee,tailFee,prod_mul_distrib,prod_pow_eq_pow_sum,mul_sum]
  have A := collectF S (fun i => 4*d i) q 1
  have B := collectG S (fun i => 4*r i) (by decide : 0 < 1) hq
  exact mul_le_mul (mul_le_mul_of_nonneg_left A (by positivity)) B
    (prod_nonneg (fun _ _ => (Gpos ..).le)) (mul_nonneg (by positivity) (Fpos ..).le)

theorem sharpSchedule {I : Type} [Fintype I] {q : ℕ} (hq : 0 < q)
    (d r : I → ℕ) (s t : Equiv.Perm I) (p : I → ℚ)
    (pos : ∀ i, 0 ≤ p i)
    (budget : ∀ i, p i ≤ ((q:ℚ)+3*r (s i)+r (t i))^d i) :
    (∏ i,p i)^4 ≤ ∏ i,sharpFee q (d i) (r i) := by
  have h (i) := pow_le_pow_left₀ (pos i) (budget i) 16
  have u (i) : p i ^ 16 ≤ ((q:ℚ)+3*r (s i)+r (t i))^(16*d i) := by rw [mul_comm (16:ℕ),pow_mul]; exact h i
  have upper (i) := (u i).trans (sharpSlot hq (d i) (r (s i)) (r (t i)))
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (prod_nonneg (fun _ _ => sharpPos ..))
  rw [←pow_mul,←prod_pow]
  apply (prod_le_prod (s:=univ) (fun i _ => by exact pow_nonneg (pos i) 16)
    (fun i _ => upper i)).trans_eq
  simp only [sharpFee,prod_mul_distrib,prod_pow]
  rw [Equiv.prod_comp s (fun i => tailFee q (4*r i)),
    Equiv.prod_comp t (fun i => tailFee q (4*r i))]
  ring

abbrev Slots := Fin 11 × Fin 4

theorem sharpWords {q : ℕ} (hq : 0 < q)
    (d r : Slots → ℕ) (s t : Equiv.Perm Slots)
    (w : ∀ i, Fin (d i) → Fin q → ℚ)
    (S : ∀ i, Finset (Fin (d i) → Fin q))
    (pos : ∀ i a h, 0 ≤ w i a h)
    (rows : ∀ i a, (∑ h,w i a h) ≤ (q:ℚ)+3*r (s i)+r (t i)) :
    (∏ i, ∑ f ∈ S i, ∏ a,w i a (f a))^4 ≤
      ∏ b : Fin 11,sharpFee q (∑ j,d (b,j)) (∑ j,r (b,j)) := by
  apply (sharpSchedule hq d r s t _ (fun i =>
    sum_nonneg (fun f _ => prod_nonneg (fun a _ => pos i a (f a))))
    (fun i => Historical.offer _ _ (w i) (S i) (pos i) (rows i))).trans
  rw [Fintype.prod_prod_type]
  exact prod_le_prod (fun i _ => prod_nonneg fun j _ => sharpPos ..)
    (fun b _ => collectSharp hq univ (fun j => d (b,j)) (fun j => r (b,j)))
end
noncomputable section
open Finset
set_option maxHeartbeats 2000000

/-- r includes all releases. Only the w wide releases can return at the earlier lag. -/
def splitFee (q d w r : ℕ) : ℚ :=
  ((q:ℚ)^(4*d)*headFee q (4*d))^4 * tailFee q (4*w)^3 * tailFee q (4*r)

theorem splitPos (q d w r : ℕ) : 0 ≤ splitFee q d w r := by
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (Gpos ..).le _)) (Gpos ..).le

theorem collectSplit {q : ℕ} (hq : 0 < q) {I : Type} [DecidableEq I] (S : Finset I)
    (d w r : I → ℕ) :
    (∏ i ∈ S,splitFee q (d i) (w i) (r i)) ≤
      splitFee q (∑ i ∈ S,d i) (∑ i ∈ S,w i) (∑ i ∈ S,r i) := by
  simp only [splitFee,headFee,tailFee,prod_mul_distrib,prod_pow,prod_pow_eq_pow_sum,mul_sum]
  have A := collectF S (fun i => 4*d i) q 1
  have B := collectG S (fun i => 4*w i) (by decide : 0 < 1) hq
  have C := collectG S (fun i => 4*r i) (by decide : 0 < 1) hq
  have nn (f : I → ℕ) : 0 ≤ ∏ i ∈ S,G (rate q 1) (4*f i) :=
    prod_nonneg (fun _ _ => (Gpos ..).le)
  have z := pow_le_pow_left₀ (prod_nonneg (fun _ _ => (Fpos ..).le)) A 4
  refine mul_le_mul ?_ C (nn r) (mul_nonneg (by positivity) (pow_nonneg (Gpos ..).le _))
  refine mul_le_mul ?_ (pow_le_pow_left₀ (nn w) B 3) (pow_nonneg (nn w) _) (by positivity)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left z (by positivity)

theorem splitSchedule {I : Type} [Fintype I] {q : ℕ} (hq : 0 < q)
    (d w r : I → ℕ) (s t : Equiv.Perm I) (p : I → ℚ)
    (pos : ∀ i, 0 ≤ p i)
    (budget : ∀ i, p i ≤ ((q:ℚ)+3*w (s i)+r (t i))^d i) :
    (∏ i,p i)^16 ≤ ∏ i,splitFee q (d i) (w i) (r i) := by
  have h (i) : p i ^ 16 ≤ ((q:ℚ)+3*w (s i)+r (t i))^(16*d i) := by
    rw [mul_comm (16:ℕ),pow_mul]
    exact pow_le_pow_left₀ (pos i) (budget i) 16
  have upper (i) := (h i).trans (sharpSlot hq (d i) (w (s i)) (r (t i)))
  rw [←prod_pow]
  apply (prod_le_prod (s:=univ) (fun i _ => pow_nonneg (pos i) 16)
    (fun i _ => upper i)).trans_eq
  simp only [splitFee,prod_mul_distrib,prod_pow]
  rw [Equiv.prod_comp s (fun i => tailFee q (4*w i)),
    Equiv.prod_comp t (fun i => tailFee q (4*r i))]

theorem splitWords {q : ℕ} (hq : 0 < q)
    (d w r : Slots → ℕ) (s t : Equiv.Perm Slots) (p : Slots → ℚ)
    (pos : ∀ i, 0 ≤ p i)
    (budget : ∀ i, p i ≤ ((q:ℚ)+3*w (s i)+r (t i))^d i) :
    (∏ i,p i)^16 ≤
      ∏ b : Fin 11,splitFee q (∑ j,d (b,j)) (∑ j,w (b,j)) (∑ j,r (b,j)) := by
  apply (splitSchedule hq d w r s t p pos budget).trans
  rw [Fintype.prod_prod_type]
  exact prod_le_prod (fun i _ => prod_nonneg fun j _ => splitPos ..)
    (fun b _ => collectSplit hq univ (fun j => d (b,j)) (fun j => w (b,j)) (fun j => r (b,j)))
end
noncomputable section
open Finset
set_option maxHeartbeats 2400000

variable {q : ℕ} {X : Type}
theorem treeNN (s : List (Branch q X)) (A : Finset (Fin q)) (x : X) :
    0 ≤ tree s A x := by
  induction s generalizing A x with
  | nil => simp [tree]
  | cons v t ih =>
    rw [tree]
    exact sum_nonneg (fun i _ => mul_nonneg (v.pos ..) (ih _ _))

def block (d : Slots → ℕ) (b : Fin 11) := ∑ j, d (b,j)

structure Plan (q : ℕ) (X : Type) where
  d : Slots → ℕ
  w : Slots → ℕ
  r : Slots → ℕ
  s : Equiv.Perm Slots
  t : Equiv.Perm Slots
  jobs : Fin 11 → List (Branch q X)
  free : Fin 11 → Finset (Fin q)
  occupied : Fin 11 → ℕ
  L : ℚ
  premium : Fin 11 → ℚ
  bias : 1 ≤ L
  nonneg : ∀ b,0 ≤ premium b
  small : ∀ b,premium b ≤ 3*q
  count : ∀ b,occupied b + (free b).card = q
  cap : ∀ b,occupied b + block d b ≤ q
  len : ∀ b,(jobs b).length = block d b
  good : ∀ b,certified (jobs b) L (premium b)
  charge : ∀ b,basic (jobs b) ≤
    ∏ j : Fin 4, ((q:ℚ)+3*w (s (b,j))+r (t (b,j))) ^ d (b,j)

def Plan.factor (P : Plan q X) (b : Fin 11) :=
    (P.L+P.premium b/q)^block P.d b * discount q (P.occupied b) (block P.d b)

def Plan.units (P : Plan q X) (b : Fin 11) :=
    splitFee q (block P.d b) (block P.w b) (block P.r b)

theorem Plan.pay (P : Plan q X) (hq : 0 < q) (x : Fin 11 → X) (rounded : Fin 11 → ℚ)
    (nn : ∀ b, 0 ≤ rounded b) (up : ∀ b,P.units b ≤ rounded b ^ 16) :
    (∏ b, tree (P.jobs b) (P.free b) (x b)) ≤ ∏ b, P.factor b * rounded b := by
  have f (b) : 0 ≤ P.factor b := by
    have l := P.bias
    have a := P.nonneg b
    exact mul_nonneg (pow_nonneg (add_nonneg (by linarith) (by positivity)) _)
      (discountNN hq (P.cap b))
  let cost := fun i : Slots => ((q:ℚ)+3*P.w (P.s i)+P.r (P.t i)) ^ P.d i
  have localPrice (b) : tree (P.jobs b) (P.free b) (x b) ≤
      P.factor b * ∏ j : Fin 4,cost (b,j) := by
    have h := treePrice hq _ _ (x b) (P.count b) (by rw [P.len];exact P.cap b)
      P.bias (P.nonneg b) (P.small b) (P.good b)
    rw [P.len] at h
    exact h.trans (mul_le_mul_of_nonneg_left (P.charge b) (f b))
  apply (prod_le_prod (s:=univ) (fun _ _ => treeNN ..) (fun b _ => localPrice b)).trans
  rw [prod_mul_distrib,prod_mul_distrib,←Fintype.prod_prod_type]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun b _ => f b))
  apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (prod_nonneg (fun b _ => nn b))
  apply (splitWords hq P.d P.w P.r P.s P.t cost (fun i => by unfold cost; positivity)
    (fun i => le_rfl)).trans
  rw [←prod_pow]
  exact prod_le_prod (fun _ _ => splitPos ..) (fun b _ => up b)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
