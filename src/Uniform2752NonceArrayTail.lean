import Uniform2752NoncePush

/-! Pay for the exceptional comparisons on the original copies. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

variable {Z T X : Type} [Fintype Z] [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]

theorem transferTail (proj : Z → T) (read : Z → X) (flat : Flat proj read)
    (event : Z → Prop) (k : ℕ)
    (test : ∀ y, ∃ e : X → Prop, (∀ z, proj z = proj y → event z → e (read z)) ∧
      ((univ.filter e).card : ℝ) ≤ (Fintype.card X : ℝ) / 2^k) :
    ((univ.filter event).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^k := by
  have constSum {V : Type} [Fintype V] :
      (∑ _v : V, (1 : ℝ)/2^k) = (Fintype.card V : ℝ)/2^k := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div]
  rw [← countCost,← constSum]
  apply onFibres proj read flat
  intro y
  obtain ⟨e,hit,small⟩ := test y
  refine ⟨fun x => cost (e x),fun _ => 1/2^k,?_,?_⟩
  · intro z eq
    refine ⟨?_,le_rfl⟩
    unfold cost
    by_cases yes : event z
    · rw [if_pos yes,if_pos (hit z eq yes)]
    · rw [if_neg yes]; split <;> norm_num
  · rw [countCost,constSum]
    exact small

structure Comparison (Z T : Type) [Fintype Z] [DecidableEq T] where
  n : ℕ
  size : n ≤ 2 * Fintype.card Alphabet
  k : Bool → ℕ
  depth : ∀ b, k b ≤ 15
  path : ∀ b, Backward Z T (k b)
  entry : Bool → (Alphabet ↪ Fin n)
  proj : Z → T
  read : Z → Row n
  flat : Flat proj read
  earlier : ∀ b i, i < k b → ∀ x y, proj x = proj y →
    (path b).read i x = (path b).read i y

namespace Comparison
variable (c : Comparison Z T)

def weight (b : Bool) (z : Z) := law ((c.path b).input z (c.entry b))

def fail (z : Z) := fee < offDiag (c.weight false z) (c.weight true z) (rowMap (c.read z))

def big (a : Bool × Alphabet) (z : Z) := (c.path a.1).heavy a.2 z
def full (y : Alphabet) (z : Z) := crowded y (c.read z)
def high (z : Z) := (∀ b, Light (c.weight b z)) ∧
  fee < clipped (c.weight false z) (c.weight true z) (rowMap (c.read z))

theorem splitFail (z : Z) (h : c.fail z) :
    (∃ a, c.big a z) ∨ (∃ y, c.full y z) ∨ c.high z := by
  by_cases e : ∃ a, c.big a z
  · exact .inl e
  have ok (b : Bool) : Light (c.weight b z) :=
    (c.path b).pushLight z (c.entry b) fun y bad => e ⟨(b,y),bad⟩
  rcases rowFail (ok false) (ok true) (c.read z) h with a | a
  · exact .inr (.inl a)
  · exact .inr (.inr ⟨ok,a⟩)

theorem weights (b : Bool) (x y : Z) (e : c.proj x = c.proj y) :
    c.weight b x = c.weight b y :=
  congrArg law ((c.path b).inputEq x y (fun j less => c.earlier b j less x y e) (c.entry b))

theorem clipPrice :
    ((univ.filter c.high).card : ℝ) ≤ (Fintype.card Z : ℝ) / 2^4095 := by
  apply transferTail c.proj c.read c.flat
  intro y
  by_cases light : ∀ b, Light (c.weight b y)
  · refine ⟨fun x => fee < clipped (c.weight false y) (c.weight true y) (rowMap x),?_,
      rowClip (light false) (light true)⟩
    intro z eq high
    rw [← c.weights false z y eq,← c.weights true z y eq]
    exact high.2
  · refine ⟨fun _ => False,?_,?_⟩
    · intro z eq high
      exact light fun b => (c.weights b z y eq) ▸ high.1 b
    · simp only [filter_false,card_empty,Nat.cast_zero]
      positivity

theorem price : (∑ z, ind (c.fail z)) ≤ Fintype.card Z * testFee := by
  refine comparison c.fail c.big c.full c.high (Fintype.card_fin _) c.splitFail
    (fun a => (c.path a.1).tail a.2 (c.depth _)) ?_ c.clipPrice
  intro y
  exact transferTail c.proj c.read c.flat (c.full y) 2042
    fun _ => ⟨crowded y,fun _ _ h => h,rowOccupancy c.size y⟩

#print axioms splitFail
#print axioms weights
#print axioms clipPrice
#print axioms price
end Comparison
#print axioms transferTail
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
