import Uniform2754ChainCompactFullMask
import Uniform2754ChainCompactFullBounds
namespace Uniform2754.ChainCompact.Full.Vector
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
set_option exponentiation.threshold 200000

def spike (a b c d : ℕ) :=
  vmax (vmax (8*a) (8*b+c)) (vmax (5*c+3*d) (c+5*d)) - (c+d)

theorem scalar_spike (a b c d : ℕ) :
    max (max (8*a) (8*b+c)) (max (5*c+3*d) (c+5*d)) = Mix.spike a b c d + (c+d) := by
  unfold Mix.spike
  omega

theorem spike_eq (a b c d : ℕ → ℕ)
    (ha : ∀ i < 66, a i < 2^464) (hb : ∀ i < 66, b i < 2^464)
    (hc : ∀ i < 66, c i < 2^464) (hd : ∀ i < 66, d i < 2^464) :
    spike (pack a) (pack b) (pack c) (pack d) =
      pack (fun i => Mix.spike (a i) (b i) (c i) (d i)) := by
  have A (i : ℕ) (hi : i < 66) : 8*a i < guard := by
    have := ha i hi
    unfold guard
    omega
  have B (i : ℕ) (hi : i < 66) : 8*b i+c i < guard := by
    have := hb i hi
    have := hc i hi
    unfold guard
    omega
  have C (i : ℕ) (hi : i < 66) : 5*c i+3*d i < guard := by
    have := hc i hi
    have := hd i hi
    unfold guard
    omega
  have D (i : ℕ) (hi : i < 66) : c i+5*d i < guard := by
    have := hc i hi
    have := hd i hi
    unfold guard
    omega
  simp only [spike,times,plus]
  rw [vmax_eq _ _ A B,vmax_eq _ _ C D,vmax_eq _ _ (fun i hi => max_lt (A i hi) (B i hi))
    (fun i hi => max_lt (C i hi) (D i hi))]
  simp only [scalar_spike]
  rw [←plus,Nat.add_sub_cancel]

#print axioms spike_eq
end Uniform2754.ChainCompact.Full.Vector
