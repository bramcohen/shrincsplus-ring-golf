import Uniform2754ChainCompactFullSpike
namespace Uniform2754.ChainCompact.Full.Vector
set_option maxHeartbeats 660000
set_option maxRecDepth 5500

def choose (R : ℕ → ℕ) (l : ℕ) (boost : Bool) :=
  if boost then 4*R 1 else if l=1 then spike (R 1) (R 2) (R 5) (R 6)
  else 4*4^l*R 0

private theorem law (P : (ℕ → ℕ) → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ)
    (mult : ∀ n f, n*P f = P (fun i => n*f i))
    (max4 : ∀ a b c d : ℕ → ℕ, (∀ i < 66, a i < 2^464) → (∀ i < 66, b i < 2^464) →
      (∀ i < 66, c i < 2^464) → (∀ i < 66, d i < 2^464) →
      S (P a) (P b) (P c) (P d) = P (fun i => Mix.spike (a i) (b i) (c i) (d i)))
    (R : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (l : ℕ) (boost : Bool)
    (h : ∀ r, R r = P (f r)) (bound : ∀ r i, i<66 → f r i < 2^464) :
    (if boost then 4*R 1 else if l=1 then S (R 1) (R 2) (R 5) (R 6)
      else 4*4^l*R 0) = P (fun i => if boost then 4*f 1 i else if l=1 then
      Mix.spike (f 1 i) (f 2 i) (f 5 i) (f 6 i) else 4*4^l*f 0 i) := by
  by_cases z : boost = true
  · simp only [z,if_true,h]
    exact mult 4 (f 1)
  by_cases e : l=1
  · simp only [z,if_false,if_pos e,h]
    exact max4 (f 1) (f 2) (f 5) (f 6) (bound 1) (bound 2) (bound 5) (bound 6)
  simp only [z,e,if_false,h]
  exact mult (4*4^l) (f 0)

theorem choose_eq (R : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (l : ℕ) (boost : Bool)
    (h : ∀ r, R r = pack (f r)) (bound : ∀ r i, i<66 → f r i < 2^464) :
    choose R l boost = pack (fun i => if boost then 4*f 1 i else if l=1 then
      Mix.spike (f 1 i) (f 2 i) (f 5 i) (f 6 i) else 4*4^l*f 0 i) := by
  exact law pack spike times spike_eq R f l boost h bound

#print axioms choose_eq
end Uniform2754.ChainCompact.Full.Vector
