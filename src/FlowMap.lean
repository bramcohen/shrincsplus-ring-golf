import RoundedFlow
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

-- A finite sparse integer row. Only entries on support take part.
structure Row (A : Type) where
  support : Finset A
  amount : A → ℕ

def direction (b : Bool) (u v : ℚ) : Prop := if b then v ≤ u else u ≤ v
theorem compose (b : Bool) (x y z : ℚ) (h : direction b x y) (i : direction b y z) :
    direction b x z := by
  cases b
  · exact le_trans h i
  · exact le_trans i h

variable {A B E : Type} (s : ℕ) (b : Bool) (r : Row A)
def read (v : A → ℚ) := ∑ a ∈ r.support, decode s (r.amount a)*v a

def arcs (options : A → Finset E) : Finset (Σ _ : A, E) := r.support.sigma options

def bump (x y : ℕ) := if b then down s x y else up s x y

def push (options : A → Finset E) (dest : A → E → B) (fee : A → E → ℕ) : Row B :=
  let src := arcs r options
  let key : (Σ _ : A, E) → B := fun p => dest p.1 p.2
  let pay := fun p : (Σ _ : A, E) => bump s b (r.amount p.1) (fee p.1 p.2)
  let add := incoming src key pay
  ⟨(src.image key).filter fun j => add j ≠ 0,add⟩

theorem pushBound (hs : 0<s) (options : A → Finset E) (dest : A → E → B) (fee : A → E → ℕ)
    (v : B → ℚ) (nn : ∀ j, 0 ≤ v j) :
    direction b
      (read s r fun a => ∑ i ∈ options a, decode s (fee a i) * v (dest a i))
      (read s (push s b r options dest fee) v) := by
  let src := arcs r options
  let key : (Σ _ : A, E) → B := fun p => dest p.1 p.2
  let pay := fun p : (Σ _ : A, E) => bump s b (r.amount p.1) (fee p.1 p.2)
  let add := incoming src key pay
  have trim : read s (push s b r options dest fee) v =
      ∑ j ∈ src.image key, decode s (add j) * v j := by
    change (∑ j ∈ (src.image key).filter (fun j => add j ≠ 0), decode s (add j)*v j) = _
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases e : add j = 0 <;> simp [e,decode]
  have all : ∀ i ∈ src, key i ∈ src.image key := fun i hi => mem_image_of_mem _ hi
  rw [trim]
  unfold add
  rw [merged _ _ _ all]
  unfold read
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_sigma' (σ:=fun _ : A => E)]
  cases b
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (roundOut hs _ _).2 (nn _)
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (roundOut hs _ _).1 (nn _)
#print axioms pushBound
end
end Short2755.Primary.Trio.Track.Block.Flow
