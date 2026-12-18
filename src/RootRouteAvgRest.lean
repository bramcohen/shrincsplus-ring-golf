import RootRouteAvgPeel
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 5000
variable (i : Fin 31) (b : Fin (load i) → Front) (j k : Fin 512)
abbrev Guards (i : Fin 31) := Fin (load i) → Guard

theorem gateLaw (f : ℚ → ℚ) :
    umean (Guards i) (fun x => f (gateFraction i b x j)) = law (Terminal.count i b j) f := by
  let e : Active i b j ≃ Fin (Terminal.count i b j) := Fintype.equivFin _
  let H := fun z : Active i b j → Guard => f (ratio z)
  calc
    _ = umean (Guards i) (fun x => H (restrictGuard i b j x).1) :=
      umean_congr fun x => congrArg f (ratioEq i b x j)
    _ = umean (Active i b j → Guard) H := by
      rw [average (restrictGuard i b j) (fun p => H p.1),umean_prod]
      simp only [umean_const]
    _ = _ := by
      unfold law
      rw [← average (Equiv.arrowCongr e (Equiv.refl Guard))]
      exact umean_congr fun z => congrArg f (ratioEquiv e z)

theorem localGate (x y : Guards i) (h : ∀ n, home i (b n) = j → x n = y n) :
    gateFraction i b x j = gateFraction i b y j := by
  rw [ratioEq,ratioEq]
  apply congrArg ratio
  funext n
  exact h n.val n.property

variable (B : Fin (load i) → Path) (R : Matrix (load i))
theorem gateMean :
    umean (Guards i) (fun x => gateFraction i (affix B R) x j) = G i B j := by
  have t := gateLaw i (affix B R) j id
  rw [stable] at t
  exact t

theorem gatePair :
    umean (Guards i) (fun x =>
       gateFraction i (affix B R) x j * gateFraction i (affix B R) x k) = GG i B j k := by
  unfold GG
  by_cases h : j = k
  · subst k
    rw [if_pos rfl]
    have w := gateLaw i (affix B R) j (fun x => x*x)
    rw [stable] at w
    exact w
  rw [if_neg h,← gateMean i j B R,←gateMean i k B R]
  exact Terminal.product (I := Fin (load i)) (A := Guard) (fun n => home i (affix B R n) = k)
    (fun x => gateFraction i (affix B R) x j) (fun x => gateFraction i (affix B R) x k)
    (fun x y q => localGate i _ j x y (fun n e => q n (e ▸ h)))
    (fun x y q => localGate i _ k x y q)

variable (p t : Path)
def lin := unitMass i * (∏ s, one i B p s) * G i B (owner i p)
def quad := unitMass i * unitMass i * (∏ s, two i B p t s) * GG i B (owner i p) (owner i t)
theorem linExact :
    umean (Draw i) (fun x => chunk i B x.1 x.2 p) = lin i B p := by
  rw [umean_prod]
  change umean (Matrix (load i)) (fun r => umean (Guards i) (fun a =>
    beforeGuard i B r p * gateFraction i (affix B r) a (owner i p))) = _
  simp_rw [umean_mul_left,gateMean,umean_mul_right]
  unfold beforeGuard lin one
  rw [umean_mul_left,Rank.product (fraction i B p)]

theorem quadExact :
    umean (Draw i) (fun x => chunk i B x.1 x.2 p * chunk i B x.1 x.2 t) = quad i B p t := by
  rw [umean_prod]
  change umean (Matrix (load i)) (fun r => umean (Guards i) (fun a =>
    beforeGuard i B r p * gateFraction i (affix B r) a (owner i p) *
      (beforeGuard i B r t * gateFraction i (affix B r) a (owner i t)))) = _
  simp only [mul_mul_mul_comm (beforeGuard i B _ p) _ (beforeGuard i B _ t),
    umean_mul_left,gatePair,umean_mul_right]
  unfold beforeGuard quad two
  simp only [mul_mul_mul_comm (unitMass i) _ (unitMass i),←prod_mul_distrib]
  rw [umean_mul_left,Rank.product (fun s m => fraction i B p s m * fraction i B t s m)]

def partialMean (s : Finset Path) := (∑ p ∈ sᶜ, lin i B p)/(2^50:ℚ)
def partialSquare (s : Finset Path) := (∑ p ∈ sᶜ, ∑ t ∈ sᶜ, quad i B p t)/(2^50:ℚ)^2

theorem complement (s : Finset Path) (x : Draw i) :
    remaining i B s x = (∑ p ∈ sᶜ, chunk i B x.1 x.2 p)/(2^50:ℚ) := by
  rcases x with ⟨r,a⟩
  unfold remaining strip
  rw [whole i B r a,umean,routes]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [←sub_div,←sum_add_sum_compl s,add_sub_cancel_left]

theorem m1 (s : Finset Path) :
    umean (Draw i) (remaining i B s) = partialMean i B s := by
  have eq := funext (complement i B s)
  rw [eq]
  unfold partialMean
  simp only [div_eq_mul_inv,umean_mul_right,umean_sum,linExact]

theorem m2 (s : Finset Path) :
    umean (Draw i) (fun x => (remaining i B s x)^2) = partialSquare i B s := by
  unfold partialSquare
  simp only [complement,div_pow]
  simp only [div_eq_mul_inv,umean_mul_right]
  apply congrArg (fun x : ℚ => x * ((2^50:ℚ)^2)⁻¹)
  simp only [pow_two,sum_mul]
  simp only [mul_sum,umean_sum,quadExact]

theorem localBill (s : Finset Path) :
    umean (Draw i) (fun x => price (remaining i B s x)) ≤
      RootIndividual.best (partialMean i B s) (partialSquare i B s) :=
  RootIndividual.moment _ (fun x => sub_nonneg.mpr (floor i B s x).2.1) (m1 i B s).le (m2 i B s).le

#print axioms localBill
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light

namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 5000

theorem threshold (i : Fin 31) (B : Fin (load i) → Path) (s : Finset Path)
    (k N : ℕ) (n : s.card ≤ N) (h : ∀ p ∈ s, k ≤ (isolated i B p).card)
    (fit : unitMass i * (N * ((9:ℚ)/255)^k) / 2^50 ≤ 3/1000) : admissible i B s := by
  have hh : 0 ≤ unitMass i := by have := scale_pos; unfold unitMass; positivity
  apply le_trans _ fit
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hh
  apply le_trans (sum_le_sum (s := s) (fun p hp =>
    show factorBound i B p ≤ ((9:ℚ)/255)^k from
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (h p hp)))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast n) (by positivity)

theorem numeric : ∀ i : Fin 31, layer i = 0 →
    unitMass i * (100 * ((9:ℚ)/255)^8) / 2^50 ≤ 3/1000 ∧
    unitMass i * (2852 * ((9:ℚ)/255)^9) / 2^50 ≤ 3/1000 ∧
    unitMass i * (80900 * ((9:ℚ)/255)^10) / 2^50 ≤ 3/1000 := by
  intro i h
  unfold unitMass
  rw [h]
  decide +kernel

def checked (S : picks) : picks := fun i B =>
  if admissible i B (S i B) then S i B else ∅

theorem valid (S : picks) : ∀ i B, admissible i B (checked S i B) := by
  intro i B
  unfold checked
  split
  · assumption
  · norm_num [admissible,bound]

def pruned (S : picks) (w : Row) :=
  ∑ i, Cells.weight w i * umean (Fin (load i) → Path) (fun B =>
    RootIndividual.best (partialMean i B (checked S i B)) (partialSquare i B (checked S i B)))

theorem finish (S : picks) (w : Row) (z : ℚ) (hz : 0 ≤ z)
    (first : Ledger.total w id + z ≤ Flex.ratio * (part true w).m) :
    Ledger.total w price ≤ pruned S w + (975/1000000) * (part true w).m := by
  apply (margin (checked S) w (valid S) z hz first).trans
  apply add_le_add _ le_rfl
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (umean_mono (fun B => localBill i B (checked S i B))) (Cells.nonneg w i)
#print axioms finish
#print axioms numeric
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light
