import Bucket
namespace Alt131.Bucket
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

def Matched (s low : ℕ) := {p : ℕ × ℕ // p.1 < radix ∧ p.2 < radix ∧
  p.1%524288 = low ∧ p.2%524288 = low ∧ residue p.1 p.2 = s%5}

abbrev Partition (s low : ℕ) :=
  Σ j : Fin 5, Fiber ((s%5 + 5 - j.val)%5) low × Fiber j.val low

def separate (s low : ℕ) (hl : low < 524288) (p : Matched s low) : Partition s low := by
  let j : Fin 5 := ⟨p.val.2/524288%5,Nat.mod_lt _ (by decide)⟩
  refine ⟨j, ⟨p.val.1,p.property.1,?_,?_⟩, ⟨p.val.2,p.property.2.1,?_,?_⟩⟩
  · rw [Nat.mod_eq_of_lt hl]; exact p.property.2.2.1
  · have h := p.property.2.2.2.2
    unfold residue at h ⊢
    dsimp [j]
    omega
  · rw [Nat.mod_eq_of_lt hl]; exact p.property.2.2.2.1
  · unfold residue
    dsimp [j]
    omega

def joinPair (s low : ℕ) (hl : low < 524288) (p : Partition s low) : Matched s low := by
  obtain ⟨j,x,y⟩ := p
  refine ⟨(x.val,y.val),x.property.1,y.property.1,?_,?_,?_⟩
  · exact x.property.2.1.trans (Nat.mod_eq_of_lt hl)
  · exact y.property.2.1.trans (Nat.mod_eq_of_lt hl)
  · have hx := x.property.2.2
    have hy := y.property.2.2
    unfold residue at hx hy ⊢
    dsimp
    omega

def pairEquiv (s low : ℕ) (hl : low < 524288) : Matched s low ≃ Partition s low where
  toFun := separate s low hl
  invFun := joinPair s low hl
  left_inv _ := by rfl
  right_inv p := by
    obtain ⟨⟨j,hj⟩,x,⟨y,hy⟩⟩ := p
    have h : y/524288%5 = j := by
      have h' := hy.2.2
      unfold residue at h'
      dsimp at h'
      omega
    subst j
    rfl

instance (s low : ℕ) : Finite (Fiber s low) := Finite.of_equiv _ (bijection s low)

theorem jointCard (s low : ℕ) (hl : low < 524288) :
    Nat.card (Matched s low) = convolution s := by
  rw [Nat.card_congr (pairEquiv s low hl)]
  unfold Partition convolution
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.card_prod,oneSide _ _ (Nat.mod_lt _ (by decide)) hl,oneSide _ _ j.isLt hl,mul_comm]

theorem jointBounds (s low : ℕ) (hl : low < 524288) :
    (1 - 4/(N:ℚ)^2)/5 ≤ (Nat.card (Matched s low) : ℚ)/(N:ℚ)^2 ∧
    (Nat.card (Matched s low) : ℚ)/(N:ℚ)^2 ≤ (1 + 6/(N:ℚ)^2)/5 := by
  rw [jointCard s low hl]
  exact pairBounds s

#print axioms jointBounds
end Alt131.Bucket
