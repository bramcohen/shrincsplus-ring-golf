import SignLogHeapRows2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open Signer.Scan.Attached (Layer)
open LowerFrames (count choose)
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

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

#print axioms siblings
#print axioms slot_count
#print axioms square_count
end Alias29.U2752.LogHeap.Meter
