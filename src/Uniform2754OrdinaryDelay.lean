import Uniform2754OrdinaryFullWidth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Full2754.Positive
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {i j : ℕ} {a : Path} {x : ℤ}
def lag (i : ℕ) := min 10 (44-(i+1))
end
def reused (i j : ℕ) (M : ℚ) := M*(2^j/(2:ℚ)^lag i)
section
structure InteriorClub {X : Type} (p : X → Path) (w : Path) (S : Finset X) (i j : ℕ) (M : ℚ) : Prop where
 first : i < 36
 width : j ≤ 8
 low : 0 ≤ M
 hit : ∀ v ∈ S, ∃ x, 0 < x ∧ x < size j ∧
  (frame w i).atSite j ((p v).site (i+1+j)) (1024+x)
 one : ∀ U ⊆ S, (∀ v ∈ U, ∀ a ∈ U, (p v).site (i+1+j)=(p a).site (i+1+j)) →
  Sparse p blank U (i+1+j) M
variable {X : Type} {p : X → Path} {w : Path} {S T : Finset X} {i j t : ℕ} {M : ℚ}
variable (h : InteriorClub p w S i j M)
include h
end
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {i j : ℕ} {M A : ℚ} {U : Finset X} (h : InteriorClub p w U i j M)
include h
end
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {i j : ℕ} {M : ℚ} {U : Finset X} {D : Finset ℤ}
end
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {u b i j J n : ℕ} {key : X → Fin u} {U V : Finset X} {v : Status} {M N : ℚ}
end
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
variable {u i j k r J n : ℕ} {key : X → Fin u} {U V : Finset X} {M : ℚ}
end
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Full2754.Positive
