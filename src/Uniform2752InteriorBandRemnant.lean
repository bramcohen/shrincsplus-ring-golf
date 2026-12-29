import Uniform2752InteriorBandArcs

/-! Each erased marker exposes a different private cell. The total
new gap is at most the sum of the erased interval lengths. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
open scoped Classical
set_option autoImplicit false

def missing (S : Finset Arc) := range 128 \ covered S

def width (x : Arc) := 2^(7-x.1.val)

variable {S E T : Finset Arc}

theorem Minimal.subset (h : Minimal S) (sub : T ⊆ S) : Minimal T := by
  intro x hx
  obtain ⟨z,hz,privateCell⟩ := h x (sub hx)
  exact ⟨z,hz,fun y hy => privateCell y (sub hy)⟩

theorem cells_range (x : Arc) : cells x ⊆ range 128 := by
  intro z hz
  exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hz).2 (min_le_left _ _))

theorem cells_width (x : Arc) : (cells x).card ≤ width x := by
  unfold cells width hi lo
  rw [Nat.card_Ico]
  have pow : 2^(7-x.1.val) = 2 * 2^(6-x.1.val) := by
    rw [show 7-x.1.val = 6-x.1.val+1 by omega,pow_succ,mul_comm]
  rw [pow]
  apply Nat.sub_le_iff_le_add.mpr
  apply le_trans (min_le_right _ _)
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Minimal.exposed (h : Minimal S) (sub : E ⊆ S) :
    E.card ≤ (missing (S \ E)).card := by
  choose z hz priv using fun x : E => h x.val (sub x.property)
  have maps (x : E) : z x ∈ missing (S \ E) := by
    refine mem_sdiff.mpr ⟨cells_range _ (hz x),?_⟩
    intro hit
    obtain ⟨y,hy,mem⟩ := mem_biUnion.mp hit
    obtain ⟨ys,ye⟩ := mem_sdiff.mp hy
    exact ye ((priv x y ys mem) ▸ x.property)
  have inj : Function.Injective z := by
    intro x y eq
    exact Subtype.ext (priv x y (sub y.property) (eq.symm ▸ hz y))
  simpa using card_le_card_of_injOn z (fun x _ => maps x) (inj.injOn (s := ↑(univ : Finset E)))

theorem lost (S E : Finset Arc) :
    (missing (S \ E)).card ≤ (missing S).card + ∑ x ∈ E, width x := by
  have inc : missing (S \ E) ⊆ missing S ∪ covered E := by
    intro z hz
    obtain ⟨bound,out⟩ := mem_sdiff.mp hz
    by_cases hit : z ∈ covered S
    · obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hit
      refine mem_union_right _ (mem_biUnion.mpr ⟨x,?_,hz⟩)
      exact by_contra fun ne => out (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hx,ne⟩,hz⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨bound,hit⟩)
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_biUnion_le).trans (sum_le_sum fun x _ => cells_width x)) _))

#print axioms Minimal.exposed
#print axioms lost
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
