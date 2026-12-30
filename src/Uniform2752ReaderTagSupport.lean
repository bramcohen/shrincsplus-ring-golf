import Uniform2752ReaderPositiveDraw

/-! ReaderTagLaw2752 §3. Multiply the selector weight into the old
leaf mass only on positive usable keys. There is no choice of a
selector at a zero-mass key, or of a default live leaf. -/
namespace Uniform2752.Reader.Prep.Leaves
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K Z : Type} [DecidableEq K] [Fintype Z] (L : Leaves K Z) (usable : K → Prop)

def active (k : K) := usable k ∧ 0 < L.mass k
abbrev LiveLeaf := {z // L.active usable (L.key z)}

variable (sel : L.LiveLeaf usable → Draw)
abbrev Mark := Σ z, (sel z).I

def price (b : L.Mark usable sel) := L.p b.1.val * (sel b.1).wt b.2
def label (b : L.Mark usable sel) := L.key b.1.val

theorem price_sum (k : K) (live : L.active usable k) :
    ∑ b ∈ univ.filter (fun b => L.label usable sel b = k), L.price usable sel b = L.mass k := by
  rw [sum_filter]
  unfold Mark
  rw [Fintype.sum_sigma, mass, sum_filter]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z => L.active usable (L.key z))
    (fun z => if L.key z = k then L.p z else 0)]
  have z : (∑ i : {z // ¬ L.active usable (L.key z)},
      if L.key i.val = k then L.p i.val else 0) = 0 := by
    refine sum_eq_zero fun i _ => if_neg ?_
    exact fun e => i.property (e.symm ▸ live)
  rw [z,add_zero]
  apply sum_congr rfl
  intro i _
  by_cases e : L.key i.val = k
  · simp only [label,price,e,if_true,← mul_sum,(sel i).total,mul_one]
  · simp only [label,price,e,if_false,sum_const_zero]

def tags : Tags K Z where
  toLeaves := L
  B := L.Mark usable sel
  w := L.price usable sel
  w_nn b := mul_nonneg (L.p_nn _) ((sel b.1).pos _).le
  tagKey := L.label usable sel
  live := L.active usable
  live_pos _ h := h.2
  tag_live b := b.1.property
  tag_mass := L.price_sum usable sel

theorem hu (k : K) (h : (L.tags usable sel).live k) : usable k := h.1

theorem full (k : K) (u : usable k) (p : 0 < (L.tags usable sel).mass k) :
    (L.tags usable sel).live k := ⟨u,p⟩

theorem price_pos (hp : ∀ z, 0 < L.p z) (b : L.Mark usable sel) :
    0 < (L.tags usable sel).w b := mul_pos (hp _) ((sel b.1).pos _)

end
end Uniform2752.Reader.Prep.Leaves
