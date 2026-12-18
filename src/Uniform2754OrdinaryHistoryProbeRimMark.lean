import Uniform2754OrdinaryHistoryProbeTreePhysicalPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

def mark (x : Site) (n j : ℕ) : Site :=
  ⟨(x.val*2^n+j+1024)%2049,by omega⟩

def offset (n : ℕ) (b : Bool) := b.toNat * 2^n

theorem above (x : Site) (b : Bool) (n j : ℕ) :
    mark (step x b) n j = mark x (n+1) (offset n b+j) := by
  apply Fin.ext
  simp only [mark,step,offset,pow_succ]
  rw [show x.val*(2^n*2)+(b.toNat*2^n+j) = (2*x.val+b.toNat)*2^n+j by ring]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem distinct (h : n ≤ 9) (u : i ≤ 2^n) (v : j ≤ 2^n)
    (e : mark x n i=mark x n j) : i=j := by
  have k : 2^n ≤ (512:ℕ) := Nat.pow_le_pow_right (by decide) h
  have g := congrArg Fin.val e
  simp only [mark] at g
  omega

theorem traced (xs : List Bool) (b : Bool) (ys : List Bool) (t : ℕ) (x : Site) :
    trace (xs++b::ys) t x (t+xs.length) =
      mark x xs.length (ordinal xs+b.toNat) := by
  apply Fin.ext
  rw [traceLast]
  simp only [mark]
  congr 1
  omega

theorem within {ys : List Bool} (h : n < ys.length) (t : ℕ) (x : Site) :
    ∃ j ≤ 2^n,trace ys t x (t+n) = mark x n j := by
  obtain ⟨xs,b,z,rfl,g⟩ := cutList ys _ h
  have k := Seam.Tree.small xs
  rw [g] at k
  have q : b.toNat ≤ 1 := by cases b <;> decide
  exact ⟨ordinal xs + b.toNat,by omega,by rw [←g,traced]⟩
#print axioms within
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
