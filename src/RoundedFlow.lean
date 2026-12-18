import DualRows
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def decode (s n : ℕ) : ℚ := (n : ℚ) / s
def up (s x y : ℕ) := (x*y+s-1)/s
def down (s x y : ℕ) := x*y/s

theorem roundOut {s : ℕ} (hs : 0<s) (x y : ℕ) :
    decode s (down s x y) ≤ decode s x * decode s y ∧
    decode s x * decode s y ≤ decode s (up s x y) := by
  have lo : down s x y * s ≤ x*y := Nat.div_mul_le_self _ _
  have hi : x*y ≤ up s x y * s := by
    have a := Nat.mod_lt (x*y+s-1) hs
    have b := Nat.div_add_mod (x*y+s-1) s
    rw [Nat.mul_comm s] at b
    unfold up
    omega
  have h : (0:ℚ)<s := by exact_mod_cast hs
  unfold decode
  constructor
  · field_simp
    exact_mod_cast lo
  · field_simp
    rw [Nat.mul_comm (up s x y) s] at hi
    exact_mod_cast hi

-- Combine all incoming arcs at their common destination. Arc weights are
-- rounded before adding. A second invocation handles the rank shift.
variable {A B : Type} (src : Finset A) (dst : Finset B) (key : A → B)
def incoming (f : A → ℕ) (j : B) := ∑ i ∈ src.filter (fun i => key i=j), f i

theorem merged {s : ℕ} (all : ∀ i ∈ src, key i ∈ dst) (f : A → ℕ) (v : B → ℚ) :
    (∑ j ∈ dst, decode s (incoming src key f j) * v j) =
      ∑ i ∈ src, decode s (f i) * v (key i) := by
  rw [←sum_fiberwise_of_maps_to all]
  refine sum_congr rfl fun j _ => ?_
  simp only [incoming,decode,Nat.cast_sum,sum_div,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem propagate {s : ℕ} (hs : 0<s) (all : ∀ i ∈ src, key i ∈ dst)
    (x y : A → ℕ) (v : B → ℚ) (nn : ∀ j ∈ dst, 0 ≤ v j) :
    (∑ j ∈ dst, decode s (incoming src key (fun i => down s (x i) (y i)) j) * v j) ≤
      (∑ i ∈ src, decode s (x i) * decode s (y i) * v (key i)) ∧
    (∑ i ∈ src, decode s (x i) * decode s (y i) * v (key i)) ≤
      ∑ j ∈ dst, decode s (incoming src key (fun i => up s (x i) (y i)) j) * v j := by
  rw [merged _ _ _ all,merged _ _ _ all]
  exact ⟨sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (roundOut hs _ _).1 (nn _ (all i hi)),
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (roundOut hs _ _).2 (nn _ (all i hi))⟩
#print axioms propagate
end
end Short2755.Primary.Trio.Track.Block.Flow
