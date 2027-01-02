import Uniform2754ChainScalarProofEg

namespace Uniform2754.ChainScalarProof
open Finset

abbrev Rates := ℕ → ℕ → ℕ → ℚ

def run (R : Rates) (f : ℕ → ℚ) (k j : ℕ) :=
  ∑ i ∈ range (k+j+1), eg x j * R k j i * f i

structure Upper (R : Rates) : Prop where
  nn : ∀ k j i, i ≤ k+j → 0 ≤ R k j i
  mass : ∀ k j, (∑ i ∈ range (k+j+1), R k j i) ≤ 6^j

def pair (R : Rates) (k j l : ℕ) :=
  eg x k * run R (fun i => run R guard i l) k j

end Uniform2754.ChainScalarProof
