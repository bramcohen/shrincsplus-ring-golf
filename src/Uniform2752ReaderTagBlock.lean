import Uniform2752ReaderPositiveDraw

/-! ReaderTagLaw2752 §§1–2. Each block carries the backward induction
statement on its remaining table. The child may choose its next
partition using both the current vector and the decoration. -/
namespace Uniform2752.Reader.Prep
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

structure Block (Y : Type) [Fintype Y] [DecidableEq Y] where
  Z : Type
  [fin : Fintype Z]
  wt : Z → ℚ
  pos : ∀ z, 0 < wt z
  value : Z → Y
  fibre : ∀ y, (∑ z, if value z = y then wt z else 0) = 1 / (Fintype.card Y : ℚ)

attribute [instance] Block.fin

namespace Block
variable {Y C R : Type} [Fintype Y] [DecidableEq Y] [Fintype C]
    [Fintype R] [DecidableEq R]

/-- Sample all remaining cells, also valid on the empty domain. -/
def finish (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y] : Block Y where
  Z := Y
  value := id
  wt _ := 1 / (Fintype.card Y : ℚ)
  pos _ := by positivity
  fibre y := by simp

variable (split : Y ≃ C × R) (dec : C → Draw) (child : ∀ v, (dec v).I → Block R)

abbrev Path := Σ v : C, Σ i : (dec v).I, (child v i).Z

def weight (z : Path dec child) : ℚ :=
  (1 / (Fintype.card C : ℚ)) * (dec z.1).wt z.2.1 * (child z.1 z.2.1).wt z.2.2

def read (z : Path dec child) : Y :=
  split.symm (z.1,(child z.1 z.2.1).value z.2.2)

theorem matching (y : Y) :
    (∑ z : Path dec child, if read split dec child z = y then weight dec child z else 0) =
      1 / (Fintype.card Y : ℚ) := by
  obtain ⟨⟨v,r⟩,rfl⟩ := split.symm.surjective y
  unfold Path
  rw [Fintype.sum_sigma, Fintype.sum_eq_single v]
  · rw [Fintype.sum_sigma]
    simp only [read, weight, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and]
    have inner (i : (dec v).I) :
        (∑ z, if (child v i).value z = r then
          (1 / (Fintype.card C : ℚ)) * (dec v).wt i * (child v i).wt z else 0) =
        (1 / (Fintype.card C : ℚ)) * (dec v).wt i * (1 / (Fintype.card R : ℚ)) := by
      rw [← (child v i).fibre r, mul_sum]
      simp only [mul_ite,mul_zero]
    simp_rw [inner]
    rw [← sum_mul, ← mul_sum,(dec v).total,mul_one,Fintype.card_congr split,
      Fintype.card_prod,Nat.cast_mul,one_div,one_div,one_div,mul_inv]
  · intro v' h
    apply sum_eq_zero
    intro z _
    exact if_neg (fun e => h (congrArg Prod.fst (split.symm.injective e)))

def node : Block Y where
  Z := Path dec child
  wt := weight dec child
  value := read split dec child
  pos z := by
    have : Nonempty C := ⟨z.1⟩
    exact mul_pos (mul_pos (by positivity) ((dec z.1).pos _)) ((child z.1 z.2.1).pos _)
  fibre := matching split dec child

end Block
end
end Uniform2752.Reader.Prep
