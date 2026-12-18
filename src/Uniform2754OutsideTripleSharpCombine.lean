import Uniform2754OutsideTripleSharpSplit
import Uniform2754OutsideTripleSharpCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
open Finset
noncomputable section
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

#print axioms Plan.pay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Age
