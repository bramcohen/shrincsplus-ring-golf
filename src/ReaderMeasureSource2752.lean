import ReaderMeasureColumn2752
import ReaderMeasureEarly2752
import ReaderMeasureRep2752

/-! Put the R4 projection on the very leaves of CM and FF.
ReaderMeasureSpace2752, keeping the same leaves. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.U2754.Images Alias29.Shortage Finset
open Short2755.Primary.RootGame.Alias29.External
open Uniform2752.Reuse.Mask (avgKeys nu)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients

structure Extension (d : Draw) where
  aux : d.I → Column → Draw
  free : (a : d.I) → (j : Column) → (aux a j).I → Finset Query

def Extension.space {d : Draw} (e : Extension d) : Space := ⟨d,e.aux,e.free⟩

variable (D : Finset Query) (coin : Draw) (tree : RawTable × Unit → coin.I → Block (D → Ans))

abbrev start := earlyDraw unpackCoefficients coin tree
variable (e : Extension (start D coin tree)) (n : ℕ)

def dummy (b : e.space.Leaf n) : TagLaw.Key D :=
  let z := Root.key coin tree b.1.1
  (z.1,secret b.1.2.1,z.2.2)

theorem dummy_mass (k : TagLaw.Key D) :
    (∑ b : e.space.Leaf n, if dummy D coin tree e n b = k then e.space.wt n b else 0) =
      TagLaw.atom D k := by
  obtain ⟨r,sk,y⟩ := k
  let P := fun a : e.space.early.I => Root.key coin tree a = (r,(),y)
  have mass : (∑ a, if P a then e.space.early.wt a else 0) =
      Root.point unpackCoefficients (r,(),y) := by
    have h := Root.mass unpackCoefficients coin tree (r,(),y)
    rw [Leaves.mass,sum_filter] at h
    exact h
  have eq (b : e.space.Leaf n) :
      dummy D coin tree e n b = (r,sk,y) ↔ P b.1.1 ∧ secret b.1.2.1 = sk := by
    simp [dummy,P,Root.key,Prod.mk.injEq,and_assoc,and_comm,and_left_comm]
  simp_rw [eq]
  rw [e.space.secret_mass n P sk,mass,← TagLaw.point_eq]
  simp only [Root.point,Root.prior,Fintype.card_unit,Nat.cast_one,mul_one,
    div_eq_mul_inv,one_mul,mul_inv_rev]
  ac_rfl

def source (π : Equiv.Perm (e.space.Leaf n)) :
    Leaves (TagLaw.Key D) (e.space.Leaf n) where
  key b := dummy D coin tree e n (π b)
  p := e.space.wt n
  p_nn b := ((e.space.draw n).pos b).le

theorem source_rep (π : Equiv.Perm (e.space.Leaf n))
    (stable : ∀ b, e.space.wt n (π b) = e.space.wt n b) :
    (source D coin tree e n π).Represents (avgKeys nu (Experiment.original D)) := by
  intro k
  rw [TagLaw.sampler_point,← dummy_mass D coin tree e n k,Leaves.mass,sum_filter,
    ← Equiv.sum_comp π]
  simp only [source,stable]

#print axioms dummy_mass
#print axioms source_rep
end
end Uniform2752.Reader.Prep.Measure
