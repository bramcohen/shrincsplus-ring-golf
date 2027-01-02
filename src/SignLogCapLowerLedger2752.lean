import SignLogHeapRows2752

namespace Alias29.U2752.LogHeap.Meter
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

section
open Signer.Scan.Attached (Layer)
open LowerFrames (count choose)
open Finset
def slots (l : Layer) := choose l 98224 101520 101064
def squares (l : Layer) := choose l 162441248 108655362 144058636
def pairs (l : Layer) := Ico 1 (count l / 2)
def side (l : Layer) (j : ℕ) := capacity l (2*j)

theorem siblings (l : Layer) {j : ℕ} (hj : j ∈ pairs l) :
    capacity l (2*j+1) = side l j := by
  have h : ∀ k : Fin (count l / 2), capacity l (2*k.val+1) = side l k.val := by
    cases l <;> decide +kernel
  exact h ⟨j,(mem_Ico.mp hj).2⟩

private theorem cut (w : ℕ → ℕ) (l : Layer) (a b d : ℕ) (ha : 1 ≤ a) (hb : a ≤ b)
    (check : ∀ i : Fin (b-a), side l (a+i.val) = d) :
    ∑ j ∈ Ico 1 b, w (side l j) = (∑ j ∈ Ico 1 a, w (side l j)) + (b-a)*w d := by
  have const (j : ℕ) (hj : j ∈ Ico a b) : w (side l j) = w d := by
    obtain ⟨x,y⟩ := mem_Ico.mp hj
    have h : side l (a+(j-a)) = d := check ⟨j-a,by omega⟩
    rw [Nat.add_sub_of_le x] at h
    rw [h]
  rw [← sum_Ico_consecutive _ ha hb]
  congr 1
  rw [sum_congr rfl const,sum_const,Nat.card_Ico,smul_eq_mul]

theorem layer0 (w : ℕ → ℕ) :
    ∑ j ∈ pairs .ht0, w (side .ht0 j) =
      1*w 11800 + 2*w 2540 + 4*w 1214 + 8*w 448 + 16*w 293 +
      32*w 129 + 64*w 74 + 128*w 64 + 256*w 8 := by
  rw [show pairs .ht0 = Ico 1 512 from rfl]
  rw [cut w .ht0 256 512 8 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht0 128 256 64 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht0 64 128 74 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht0 32 64 129 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht0 16 32 293 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht0 8 16 448 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht0 4 8 1214 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht0 2 4 2540 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht0 1 2 11800 (by decide) (by decide) (by decide +kernel)]
  simp only [Ico_self,sum_empty,zero_add]

theorem layer1 (w : ℕ → ℕ) :
    ∑ j ∈ pairs .ht1, w (side .ht1 j) =
      1*w 9270 + 2*w 2283 + 4*w 1185 + 8*w 627 + 16*w 344 +
      32*w 140 + 64*w 81 + 120*w 69 + 248*w 9 + 496*w 3 := by
  rw [show pairs .ht1 = Ico 1 992 from rfl]
  rw [cut w .ht1 496 992 3 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht1 248 496 9 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht1 128 248 69 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht1 64 128 81 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht1 32 64 140 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht1 16 32 344 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht1 8 16 627 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht1 4 8 1185 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht1 2 4 2283 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht1 1 2 9270 (by decide) (by decide) (by decide +kernel)]
  simp only [Ico_self,sum_empty,zero_add]

theorem layer2 (w : ℕ → ℕ) :
    ∑ j ∈ pairs .ht2, w (side .ht2 j) =
      1*w 10988 + 2*w 2482 + 4*w 1237 + 8*w 458 + 16*w 293 +
      32*w 135 + 64*w 105 + 128*w 64 + 256*w 8 := by
  rw [show pairs .ht2 = Ico 1 512 from rfl]
  rw [cut w .ht2 256 512 8 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht2 128 256 64 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht2 64 128 105 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht2 32 64 135 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht2 16 32 293 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht2 8 16 458 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht2 4 8 1237 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht2 2 4 2482 (by decide) (by decide) (by decide +kernel)]
  rw [cut w .ht2 1 2 10988 (by decide) (by decide) (by decide +kernel)]
  simp only [Ico_self,sum_empty,zero_add]

theorem slot_count (l : Layer) : ∑ j ∈ pairs l, 2 * side l j = slots l := by
  cases l with
  | ht0 => rw [layer0 (fun d => 2 * d)] <;> decide
  | ht1 => rw [layer1 (fun d => 2 * d)] <;> decide
  | ht2 => rw [layer2 (fun d => 2 * d)] <;> decide

theorem square_count (l : Layer) : ∑ j ∈ pairs l, side l j ^ 2 = squares l := by
  cases l with
  | ht0 => rw [layer0 (fun d => d ^ 2)] <;> decide
  | ht1 => rw [layer1 (fun d => d ^ 2)] <;> decide
  | ht2 => rw [layer2 (fun d => d ^ 2)] <;> decide
end

section
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
open Finset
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
end

end Alias29.U2752.LogHeap.Meter
