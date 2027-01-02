import Mathlib.Data.Fintype.EquivFin

/-! Recover the replacement from its destination word. See ReaderMiddleQuota2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {W A : Type} [Fintype W]

omit [Fintype W] in
theorem reversible_of_card (s d : Finset W) (cap : s.card ≤ d.card) :
    ∃ f g : W → W, ∀ x ∈ s, f x ∈ d ∧ g (f x) = x := by
  have le : Fintype.card (↥s) ≤ Fintype.card (↥d) := by
    rw [Fintype.card_coe,Fintype.card_coe]
    exact cap
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let send := fun x : ↥s => (e x).val
  have inj : Function.Injective send := fun _ _ eq => e.injective (Subtype.ext eq)
  let f := fun x => if h : x ∈ s then send ⟨x,h⟩ else x
  refine ⟨f,Function.extend send Subtype.val id,?_⟩
  intro x hx
  have eq : f x = send ⟨x,hx⟩ := dif_pos hx
  rw [eq]
  exact ⟨(e ⟨x,hx⟩).property,inj.extend_apply Subtype.val id ⟨x,hx⟩⟩

variable (source : W → Prop) (allow : W → A → Prop)
    (word : W → A) (dest : A → W → Prop)

def WordPairQuota : Prop :=
  ∀ a t,
    (univ.filter fun w => source w ∧ word w = a ∧ allow w t).card ≤
      (univ.filter fun z => word z = t ∧ dest a z).card

theorem word_pair_quota_iff :
    WordPairQuota source allow word dest ↔
      ∃ edit undo : W → A → W, ∀ w, source w → ∀ t, allow w t →
        word (edit w t) = t ∧ undo (edit w t) (word w) = w ∧ dest (word w) (edit w t) := by
  constructor
  · intro bound
    let src := fun a t => univ.filter fun w => source w ∧ word w = a ∧ allow w t
    let dst := fun a t => univ.filter fun z => word z = t ∧ dest a z
    have pair := fun a t => reversible_of_card (src a t) (dst a t) (bound a t)
    let f := fun a t => (pair a t).choose
    let g := fun a t => (pair a t).choose_spec.choose
    refine ⟨fun w t => f (word w) t w,fun z a => g a (word z) z,?_⟩
    intro w hw t ht
    have here : w ∈ src (word w) t := mem_filter.mpr ⟨mem_univ _,hw,rfl,ht⟩
    have valid : f (word w) t w ∈ dst (word w) t ∧
        g (word w) t (f (word w) t w) = w :=
      (pair (word w) t).choose_spec.choose_spec w here
    obtain ⟨read,offer⟩ := (mem_filter.mp valid.1).2
    refine ⟨read,?_,offer⟩
    change g (word w) (word (f (word w) t w)) (f (word w) t w) = w
    rw [read]
    exact valid.2
  · rintro ⟨edit,undo,valid⟩ a t
    let s := univ.filter fun w => source w ∧ word w = a ∧ allow w t
    have row (w) (hw : w ∈ s) :
        word (edit w t) = t ∧ undo (edit w t) a = w ∧ dest a (edit w t) := by
      obtain ⟨live,eq,ok⟩ := (mem_filter.mp hw).2
      rw [← eq]
      exact valid w live t ok
    refine card_le_card_of_injOn (fun w => edit w t) ?_ ?_
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _,(row w hw).1,(row w hw).2.2⟩
    · intro w hw z hz same
      change edit w t = edit z t at same
      rw [← (row w hw).2.1,← (row z hz).2.1,same]

#print axioms reversible_of_card
#print axioms word_pair_quota_iff
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
