import Uniform2754IncompletePrefixResidues
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

def residueCount (n : ℕ) (d : ℤ) :=
  2^n / 2049 + if d % 2049 < size n % 2049 then (1:ℕ) else 0

theorem residueSame (n : ℕ) {d e : ℤ} (eq : Geometry.same d e) :
    residueCount n d = residueCount n e := by
  unfold Geometry.same at eq
  unfold residueCount
  rw [eq]

theorem residueMirror (n : ℕ) (d : ℤ) :
    residueCount n (size n - 1 - d) = residueCount n d := by
  unfold residueCount
  split_ifs <;> omega

theorem residueWrap (x n y : ℕ) :
    wraps x n y = residueCount n ((y:ℤ) - size n * x) := by
  have e : (size n * (x:ℤ)) = ↑(x*2^n) := by
    simp [size,mul_comm]
  rw [residueCount,e,wraps,offset]
  have h : size n = ↑((2:ℕ)^n) := by simp [size]
  rw [h]
  split_ifs <;> omega

#print axioms residueMirror
#print axioms residueWrap
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
