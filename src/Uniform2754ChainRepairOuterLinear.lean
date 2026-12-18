import Uniform2754ChainRepairFourScope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


structure Instance (n j : ℕ) where
  key : Fin 3
  sample : Ticket
  length : Fin 63
  start : ℤ
  listed : Demand n
  d : Plan n key sample j length start listed
  mult : ℚ
  nn : 0 ≤ mult

namespace Grouped

variable {j : ℕ} {I : Type} (S : Finset I) (L : I → Instance n j)

def linear (C : ℕ → ℚ) (t B m : ℕ) (p : ℚ) (n : ℕ) (v : ℕ → ℚ) :=
  ∑ h∈range (n+1),C h * (price p B m * base t B ^ h) *
    ((n.descFactorial h:ℚ)*v 0 + ∑ b∈Icc 2 h,(count n h b:ℚ)*v b/discount B t^(b-1))

def read (Z : Scale) (b : ℕ) := if b=0 then fun _ : ℕ => (1:ℚ) else Z.V b

def inputs (c : ℚ) (Z : Scale) (b : ℕ) :=
  ∑ i∈S,(L i).mult*(L i).d.terms c (read Z b) b

def value (c : ℚ) := ∑ i∈S,(L i).mult*(L i).d.weight c

theorem identity (c : ℚ) (Z : Scale) (t B m : ℕ) (p : ℚ) (C : ℕ → ℚ) :
    (∑ i∈S,(L i).mult*(L i).d.costSum c t B m p Z C) =
      linear C t B m p n (inputs S L c Z) := by
  unfold linear Plan.costSum
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  have eq (i : I) (v : ℚ) : (L i).mult*(C h*(price p B m * base t B ^ h)*v) =
      C h*(price p B m * base t B ^ h)*((L i).mult*v) := mul_left_comm _ _ _
  simp only [eq]
  rw [←mul_sum]
  refine congrArg (fun q : ℚ => C h*(price p B m * base t B ^ h)*q) ?_
  simp only [Plan.summed,mul_add,mul_sum,sum_add_distrib]
  congr 1
  · rw [inputs,mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_left_comm];simp [read]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have g := (mem_Icc.mp hb).1
  simp only [inputs,read,if_neg (show b≠0 by omega),mul_sum,sum_div]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem monotone {v w : ℕ → ℚ} (t B m : ℕ) {p : ℚ} (hp : 0 ≤ p)
    (C : ℕ → ℚ) (hc : ∀ i,0 ≤ C i)
    (h : ∀ i ≤ n,i≠1 → v i ≤ w i) :
    linear C t B m p n v  ≤  linear C t B m p n w := by
  refine sum_le_sum fun a u => ?_
  have z := mem_range.mp u
  have c := hc a
  apply mul_le_mul_of_nonneg_left
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h _ (by omega) (by decide)) (by positivity)
    refine sum_le_sum fun b d => ?_
    obtain ⟨i,k⟩ := mem_Icc.mp d
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h b (by omega) (by omega)) (by positivity)) (by unfold discount;positivity)
  unfold price base
  positivity

theorem projected {m : ℕ} {p c : ℚ} (hc : 1 ≤ c) {v : ℕ → ℕ} (cert : Plan.Projected n B v)
    (lo : 29 ≤ n) (hi : n ≤ 73)
    (h : ∀ i∈S,loose (B/4) (L i).d.Q) (g : ∀ i∈S,∀ a,loose (B/4) ((L i).d.A a))
    (Z : Scale) (zero : ∀ r,Z.V r 0=0)
    (route : Route n (j+1) m p) (start : j+1  ≤  m) (stop : m ≤ B) (cut : j+12 ≤ B)
    {W : ℕ → ℚ} (offer : ∀ b ≤ n,b≠1 → inputs S L c Z b ≤ W b) :
    value S L c  ≤  linear (Coins.Integers.census v) (j+12) B m p n W := by
  refine le_trans ?_ (monotone _ _ _ (pathNN route) _ (fun i => by
    unfold Coins.Integers.census Coins.Integers.norm;positivity) offer)
  rw [←identity]
  exact sum_le_sum fun i e => mul_le_mul_of_nonneg_left ((L i).d.suffixPrice hc cert
    lo hi (h i e) (g i e) Z zero route start stop cut) (L i).nn

theorem direct {p c : ℚ} (hc : 1 ≤ c) (lo : 29 ≤ n) (hi : n ≤ 73)
    (Z : Scale) (route : Route n (j+1) 44 p)
    {w : ℚ} (offer : inputs S L c Z 0 ≤ w) :
    value S L c  ≤  p*w := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left offer (pathNN route))
  rw [inputs,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((L i).d.firstPrice hc lo hi route) (L i).nn
#print axioms projected
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

