import Uniform2752NonceSplice

/-! Bounded changes on the actual finite word array. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

variable {n : ℕ}

theorem meanStep (F : Row n → ℝ) (i : Fin n) (c : ℝ)
    (step : ∀ x y : Row n, (∀ j, j ≠ i → x j = y j) → |F x - F y| ≤ c)
    (x : Row n) : |mean F (i.val+1) x - mean F i.val x| ≤ c := by
  have each (y : Row n) :
      |F (splice (i.val+1) x y) - F (splice i.val x y)| ≤ c := by
    apply step
    intro j ne
    have diff : j.val ≠ i.val := fun e => ne (Fin.ext e)
    unfold splice
    split_ifs <;> first | rfl | omega
  have pos : (0 : ℝ) < Fintype.card (Row n) := by positivity
  rw [mean,mean,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := univ) (fun y _ => each y)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

structure Light (u : Fin n → ℝ) : Prop where
  total : ∑ i, u i = 1
  bounds : ∀ i, u i ∈ Set.Icc 0 (2^20 * fee)

def extendMass (u : Fin n → ℝ) (i : ℕ) := if h : i < n then u ⟨i,h⟩ else 0

theorem extendAt (u : Fin n → ℝ) (i : ℕ) (h : i < n) :
    extendMass u i = u ⟨i,h⟩ := dif_pos h

theorem extendTotal {u : Fin n → ℝ} (hu : Light u) : ∑ i ∈ range n, extendMass u i = 1 := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [show ∀ j : Fin n, extendMass u j.val = u j from fun j => extendAt u j.val j.isLt]
  exact hu.total

def statistic (u w : Fin n → ℝ) (x : Row n) := clipped u w (fun i => project (x i))

theorem lightTail {u w : Fin n → ℝ} (hu : Light u) (hw : Light w)
    (low : average (statistic u w) ≤ 63/64 * fee) :
    ((univ.filter (fun z => fee < statistic u w z)).card : ℝ) ≤
      (Fintype.card (Row n) : ℝ) / 2^4095 := by
  let F := statistic u w
  have step (i : ℕ) (hi : i < n) (x : Row n) :
      |mean F (i+1) x - mean F i x| ≤ 2*cap*(extendMass u i+extendMass w i) := by
    rw [extendAt u i hi,extendAt w i hi]
    refine meanStep F ⟨i,hi⟩ _ ?_ x
    intro a b same
    exact clipChange u w (fun j => (hu.bounds j).1) (fun j => (hw.bounds j).1)
      (fun j => project (a j)) (fun j => project (b j)) ⟨i,hi⟩
      (fun j ne => congrArg project (same j ne))
  have h := clippedTail n (extendMass u) (extendMass w) (extendTotal hu) (extendTotal hw)
    (fun i hi => by rw [extendAt u i hi]; exact hu.bounds _)
    (fun i hi => by rw [extendAt w i hi]; exact hw.bounds _)
    (mean F) (average F) low (startMean F) step (fun i _ => centered F i (average F))
  simpa only [endMean] using h

#print axioms meanStep
#print axioms extendAt
#print axioms extendTotal
#print axioms lightTail
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
