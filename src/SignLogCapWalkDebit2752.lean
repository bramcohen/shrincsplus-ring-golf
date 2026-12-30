import SignLogCapWalkSum2752

/-! See docs/reduction/LogCapTopPath2752.md. -/
namespace Alias29.U2752.SignerLog.WalkPrice
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d i u t k a b : ℕ}

def node (d i u : ℕ) := 4*i*(i-1) + 8*d*u + 1500*(i+u)

theorem insert_cost (d i u : ℕ) :
    node d (i+1) u = node d i u + (8*i+1500) := by
  unfold node
  cases i with
  | zero => simp <;> ring
  | succ i => simp only [Nat.add_sub_cancel]; ring

theorem use_cost (d i u : ℕ) :
    node d i (u+1) = node d i u + (8*d+1500) := by
  unfold node
  ring

theorem node_le (hi : i ≤ 2*d) (hu : u ≤ d) :
    node d i u ≤ 24*d^2 + 4500*d := by
  calc
    _ ≤ 4*(2*d)*(2*d) + 8*d*d + 1500*(2*d+d) := by
      unfold node
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hi) (by omega))
        (Nat.mul_le_mul_left _ hu)) (Nat.mul_le_mul_left _ (Nat.add_le_add hi hu))
    _ = _ := by ring

def base (t : ℕ) := t / 2 * (t / 2 + t % 2)

theorem base_step (t : ℕ) : base (t+1) = base t + (t/2 + t%2) := by
  unfold base
  by_cases h : t % 2 = 0
  · rw [show (t+1)/2 = t/2 by omega, show (t+1)%2 = 1 by omega,h]
    ring
  · rw [show (t+1)/2 = t/2+1 by omega, show (t+1)%2 = 0 by omega,
      show t%2 = 1 by omega]
    ring

theorem scanned (hk : k ≤ t/2 + t%2) (ht : t < 2*d) :
    base t + k ≤ base (t+1) ∧ base (t+1) ≤ d^2 := by
  refine ⟨by rw [base_step]; omega, ?_⟩
  unfold base
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem combined (ha : a < d) (hb : b ≤ d) :
    a*d+b ≤ (a+1)*d ∧ (a+1)*d ≤ d^2 := by
  constructor
  · rw [Nat.add_mul, one_mul]; omega
  · rw [sq]; exact Nat.mul_le_mul_right d ha

structure Bill where
  left : ℕ
  right : ℕ
  useL : ℕ
  useR : ℕ
  lazyTests : ℕ
  gridTests : ℕ
  draws : ℕ
  rows : ℕ

structure Bill.Valid (v : Bill) (d : ℕ) : Prop where
  li : v.left ≤ 2*d
  ri : v.right ≤ 2*d
  lu : v.useL ≤ d
  ru : v.useR ≤ d
  ls : v.lazyTests ≤ d^2
  gs : v.gridTests ≤ d^2
  da : v.draws ≤ 2*d
  ro : v.rows ≤ d

def Bill.price (v : Bill) (d : ℕ) :=
  node d v.left v.useL + node d v.right v.useR +
    5*v.lazyTests + 9*v.gridTests + 1500*(v.draws+v.rows)

theorem Bill.Valid.le {v : Bill} (h : v.Valid d) :
    v.price d ≤ 62*d^2 + 13500*d := by
  have := node_le h.li h.lu
  have hr := node_le h.ri h.ru
  unfold Bill.price
  obtain ⟨_,_,_,_,_,_,_,_⟩ := h
  omega

def hashes (v : ℕ → Bill) := ∑ j ∈ Ico 1 412, ((v j).left + (v j).right)

def cycles (v : ℕ → Bill) (frames : ℕ) :=
  (∑ j ∈ Ico 1 412, (v j).price (size j)) + 1500*frames

theorem total {v : ℕ → Bill} {frames : ℕ}
    (h : ∀ j ∈ Ico 1 412, (v j).Valid (size j)) (hf : frames ≤ 824) :
    hashes v ≤ 119140 ∧ cycles v frames ≤ 4107830338 := by
  rw [← blocks, ← ordinary]
  constructor
  · apply sum_le_sum
    intro j hj
    have := (h j hj).li
    have := (h j hj).ri
    omega
  · exact Nat.add_le_add (sum_le_sum fun j hj => (h j hj).le) (Nat.mul_le_mul_left _ hf)

#print axioms insert_cost
#print axioms use_cost
#print axioms scanned
#print axioms combined
#print axioms total
end Alias29.U2752.SignerLog.WalkPrice
