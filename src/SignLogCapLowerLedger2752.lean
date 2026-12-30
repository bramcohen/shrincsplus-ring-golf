import SignLogCapLowerSum2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open Finset
set_option autoImplicit false
set_option maxHeartbeats 950000

def tri (n : ℕ) := n*(n-1)/2

theorem tri_step (n : ℕ) : tri (n+1) = tri n + n := by
  unfold tri
  have h : (n+1)*n = n*(n-1)+n+n := by
    cases n with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [Nat.add_sub_cancel,h]
  omega

theorem older {i j d : ℕ} (a : i ≤ d) (b : j ≤ d) : tri i + tri j ≤ d^2 := by
  have x := Nat.mul_le_mul a (show i-1 ≤ d by omega)
  have y := Nat.mul_le_mul b (show j-1 ≤ d by omega)
  unfold tri
  rw [sq]
  omega

def start (t : ℕ) := t/2*(t/2+t%2)

theorem advance (t : ℕ) : start (t+1) = start t + (t/2+t%2) := by
  unfold start
  by_cases h : t%2 = 0
  · rw [show (t+1)/2 = t/2 by omega,show (t+1)%2 = 1 by omega,h]
    ring
  · rw [show (t+1)/2 = t/2+1 by omega,show (t+1)%2 = 0 by omega,
      show t%2 = 1 by omega]
    ring

theorem partners {t k d : ℕ} (ht : t < 2*d) (hk : k ≤ t/2+t%2) :
    start t + k ≤ start (t+1) ∧ start (t+1) ≤ d^2 := by
  refine ⟨by rw [advance]; omega,?_⟩
  unfold start
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

def work (l : Layer) := 11*(squares l - capacity l 2 ^ 2) +
  5120*capacity l 2 + 764*slots l

def below (l : Layer) := Ico 2 (count l / 2)

theorem deeper (l : Layer) :
    ∑ j ∈ below l, side l j ^ 2 = squares l - capacity l 2 ^ 2 := by
  have h := square_count l
  unfold pairs at h
  rw [← sum_Ico_consecutive _ (show 1 ≤ 2 by decide)
    (show 2 ≤ count l / 2 by cases l <;> decide)] at h
  have one : Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [one,sum_singleton] at h
  change capacity l 2 ^ 2 + (∑ j ∈ below l, side l j ^ 2) = squares l at h
  omega

theorem ledger {l : Layer} {a b : ℕ → ℕ} {indexed linear : ℕ}
    (h : ∀ j ∈ below l, a j ≤ side l j ^ 2 ∧ b j ≤ side l j ^ 2)
    (root : indexed ≤ 256*(2*capacity l 2)) (control : linear ≤ 764*slots l) :
    (∑ j ∈ below l, (4*a j + 7*b j)) + 10*indexed + linear ≤ work l := by
  have le : (∑ j ∈ below l, (4*a j + 7*b j)) ≤
      ∑ j ∈ below l, 11*side l j^2 := by
    apply sum_le_sum
    intro j hj
    obtain ⟨x,y⟩ := h j hj
    omega
  rw [← mul_sum,deeper] at le
  unfold work
  omega

#print axioms tri_step
#print axioms older
#print axioms advance
#print axioms partners
#print axioms deeper
#print axioms ledger
end Alias29.U2752.LogHeap.Meter
