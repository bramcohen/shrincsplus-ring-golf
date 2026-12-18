import Guard
namespace Alt131.Bucket
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

def N : ℕ := A * 2^101
def Q : ℕ := N / 5
def rem5 (s y : ℕ) := (s%5+5-y/524288%5)%5
def count (r : ℕ) := if r < 2 then Q+1 else Q

theorem split : N = 5*Q+2 ∧ radix = N*524288 := by decide +kernel

theorem inRange (s y u : ℕ) :
    rebuild s y u < radix ↔ u < count (rem5 s y) := by
  rw [split.2, split.1]
  change (u*5 + rem5 s y)*524288 + y%524288 < _ ↔ _
  have hr : rem5 s y < 5 := Nat.mod_lt _ (by decide)
  unfold count
  split <;> omega

theorem succeeds (s y u : ℕ) :
    checkedJoin s y u = some (rebuild s y u) ↔ u < count (rem5 s y) := by
  simp [checkedJoin,inRange]

def Fiber (s y : ℕ) := {x : ℕ // x < radix ∧ x%524288 = y%524288 ∧ residue x y = s%5}

theorem recover (s y x : ℕ) (hl : x%524288 = y%524288) (hr : residue x y = s%5) :
    rebuild s y (x/524288/5) = x := by
  unfold rebuild
  rw [← hr]
  unfold residue
  omega

def bijection (s y : ℕ) : Fin (count (rem5 s y)) ≃ Fiber s y where
  toFun u :=
    let h := accepted ((succeeds s y u.val).mpr u.isLt)
    ⟨rebuild s y u.val, h.1,h.2.1,h.2.2.2⟩
  invFun x := ⟨x.val/524288/5, (inRange s y _).mp (by
    rw [recover s y x.val x.property.2.1 x.property.2.2]
    exact x.property.1)⟩
  left_inv u := Fin.ext (accepted ((succeeds s y u.val).mpr u.isLt)).2.2.1
  right_inv x := Subtype.ext (recover s y x.val x.property.2.1 x.property.2.2)

theorem exactCard (s y : ℕ) : Nat.card (Fiber s y) = count (rem5 s y) := by
  rw [← Nat.card_congr (bijection s y),Nat.card_fin]

noncomputable def mass (s y : ℕ) : ℚ := Nat.card (Fiber s y) / (N:ℚ)

theorem fixed (s y : ℕ) :
    (1 - 2/(N:ℚ))/5 ≤ mass s y ∧ mass s y ≤ (1 + 3/(N:ℚ))/5 := by
  unfold mass
  rw [exactCard]
  unfold count
  split <;> decide +kernel

theorem precision :
    3/(N:ℚ) < 1/2^106 ∧ 6/(N:ℚ)^2 < 1/2^213 := by decide +kernel

-- Uniform quotient on one side after fixing the sibling and the public
-- residue. This upper bound concerns a point in the allowable fiber.
theorem posterior (s y : ℕ) :
    0 < Nat.card (Fiber s y) ∧
    (1:ℚ) / Nat.card (Fiber s y) ≤ (1 + 1/2^106)*(5/(N:ℚ)) := by
  rw [exactCard]
  unfold count
  split <;> decide +kernel

-- Conditional comparison for arbitrary nonnegative downstream weights.
-- I may encode the sibling, an earlier history, or the public residue itself.
theorem weighted {I : Type} [Fintype I] (s y : I → ℕ) (w : I → ℚ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * mass (s i) (y i)) ≤ (1+3/(N:ℚ)) * (∑ i, w i / 5) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ w i * ((1+3/(N:ℚ))/5) := mul_le_mul_of_nonneg_left (fixed _ _).2 (hw i)
    _ = _ := by ring

-- Count the residues of one uniform quotient with any prescribed low bits.
theorem oneSide (r low : ℕ) (hr : r < 5) (hl : low < 524288) :
    Nat.card (Fiber r low) = count r := by
  rw [exactCard]
  have h : rem5 r low = r := by unfold rem5; omega
  rw [h]

-- The other sibling's quotient residue j has weight count j. Given j,
-- the matching quotient has count ((s + 5 - j) % 5) possibilities.
def convolution (s : ℕ) : ℕ :=
  ∑ j : Fin 5, count j.val * count ((s%5+5-j.val)%5)

theorem shiftCount (s y : ℕ) : Nat.card (Fiber s y) =
    count ((s%5+5-(y/524288)%5)%5) := exactCard s y

theorem counts : (∑ j : Fin 5, count j.val) = N := by
  rw [Fin.sum_univ_five]
  decide +kernel

theorem pairBounds (s : ℕ) :
    (1 - 4/(N:ℚ)^2)/5 ≤ (convolution s : ℚ)/(N:ℚ)^2 ∧
    (convolution s : ℚ)/(N:ℚ)^2 ≤ (1 + 6/(N:ℚ)^2)/5 := by
  unfold convolution
  rw [Fin.sum_univ_five]
  have h : s%5 < 5 := Nat.mod_lt _ (by decide)
  generalize s%5 = k at *
  interval_cases k <;> decide +kernel

#print axioms exactCard
#print axioms fixed
#print axioms posterior
#print axioms weighted
#print axioms pairBounds
end Alt131.Bucket
