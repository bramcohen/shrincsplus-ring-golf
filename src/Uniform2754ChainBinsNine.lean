import Uniform2754ChainBinsMasked
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Paired.ChainHistory Uniform2754.ChainActive Uniform2754.ChainMask
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

structure Nine where
  center : ℕ
  entrant : ℕ
  special : ℕ
  deriving DecidableEq, Repr

def three (f : Kind → ℕ) := f .one + 2^24 * f .two + 2^48 * f .center

def nine (u b r m : ℕ) (t : Quad) : Nine where
  center := three (masked u b 0 m t .center)
  entrant := three (masked u b 0 m t .free)
  special := three (masked u b r m t .free)

noncomputable def threeEntries (u b r : ℕ) (S : Finset ℕ) (t : Quad) (c : Kind) :=
  three fun y => Uniform2754.ChainActive.entries u b c (Uniform2754.ChainActive.role r) S y t

theorem nineEq (u b r m : ℕ) (t : Quad) (ht : ∀ i, t i ≤ Paths.cap b + 1) :
    nine u b r m t = ⟨threeEntries u b 0 (bits m) t .center,
      threeEntries u b 0 (bits m) t .free,threeEntries u b r (bits m) t .free⟩ := by
  simp only [nine,threeEntries,maskedEq _ _ _ _ _ _ _ ht]

theorem sameEntry (u b r : ℕ) (S : Finset ℕ) (t : Quad) (c : Kind)
    (hc : c = .free ∨ c = .fresh ∨ c = .older) (y : Kind) :
    Uniform2754.ChainActive.entries u b c (Uniform2754.ChainActive.role r) S y t =
    Uniform2754.ChainActive.entries u b .free (Uniform2754.ChainActive.role r) S y t := by
  rcases hc with rfl|rfl|rfl <;> rfl

theorem entryZero (u b r : ℕ) (S : Finset ℕ) (t : Quad) (c y : Kind)
    (hy : y ≠ .one) (hz : y ≠ .two) (hw : y ≠ .center) :
    Uniform2754.ChainActive.entries u b c (Uniform2754.ChainActive.role r) S y t = 0 := by
  apply sum_eq_zero
  intro k _
  have h : output (move k) ≠ y := by unfold output;split_ifs <;> exact Ne.symm (by assumption)
  simp [Uniform2754.ChainActive.scalar,h]

#print axioms nineEq
#print axioms sameEntry
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
