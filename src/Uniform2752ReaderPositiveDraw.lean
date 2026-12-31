import Uniform2752ReaderPreparation

/-! ReaderTagLaw2752 §§1,3. Positive support, normalization of a
conditional decoration kernel and finite pushforward. -/
namespace Uniform2752.Reader.Prep
open Short2755.Primary.RateAudit (Law)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

structure Draw where
  I : Type
  [fin : Fintype I]
  wt : I → ℚ
  pos : ∀ i, 0 < wt i
  total : ∑ i, wt i = 1

attribute [instance] Draw.fin

namespace Draw
variable {A : Type} [Fintype A] (p : Law A)

theorem positive_sum : ∑ a : {a // 0 < p.wt a}, p.wt a.val = 1 := by
  have t := p.unit
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => 0 < p.wt a)] at t
  have z : ∑ a : {a // ¬ 0 < p.wt a}, p.wt a.val = 0 :=
    sum_eq_zero fun a _ => le_antisymm (le_of_not_gt a.property) (p.pos _)
  rwa [z,add_zero] at t

def support : Draw where
  I := {a // 0 < p.wt a}
  wt a := p.wt a.val
  pos a := a.property
  total := positive_sum p

variable (d : Draw) {B : Type} [DecidableEq B] (f : d.I → B)

def imageLaw : Law (↥(univ.image f)) where
  wt b := ∑ i ∈ univ.filter (fun i => f i = b.val), d.wt i
  pos _ := sum_nonneg fun i _ => (d.pos i).le
  unit := by
    let g : d.I → ↥(univ.image f) := fun i => ⟨f i,mem_image_of_mem f (mem_univ _)⟩
    have e : ∀ i b, g i = b ↔ f i = b.val := fun i b => Subtype.ext_iff
    have h := sum_fiberwise (s := univ) (g := g) d.wt
    simp only [e] at h
    exact h.trans d.total

theorem image_pos (b : ↥(univ.image f)) : 0 < (imageLaw d f).wt b := by
  obtain ⟨i,_,hi⟩ := mem_image.mp b.property
  exact sum_pos (fun j _ => d.pos j) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

def push : Draw where
  I := ↥(univ.image f)
  wt := (imageLaw d f).wt
  pos := image_pos d f
  total := (imageLaw d f).unit

variable (n : ℕ) (k : A → ℚ)

def normalized (hn : 0 < n) (hk : ∀ a, 0 ≤ k a) (mass : ∑ a, k a = 1 / (n : ℚ)) :
    Law A where
  wt a := n * k a
  pos a := mul_nonneg (Nat.cast_nonneg _) (hk a)
  unit := by
    rw [← mul_sum,mass]
    have hp : (n : ℚ) ≠ 0 := by positivity
    field_simp

theorem recover (hn : 0 < n) (hk : ∀ a, 0 ≤ k a) (mass : ∑ a, k a = 1 / (n : ℚ)) (a : A) :
    (1 / (n : ℚ)) * (normalized n k hn hk mass).wt a = k a := by
  change (1 / (n : ℚ)) * (n * k a) = k a
  have hp : (n : ℚ) ≠ 0 := by positivity
  field_simp

end Draw
end
end Uniform2752.Reader.Prep
