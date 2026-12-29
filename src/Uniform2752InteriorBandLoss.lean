import Uniform2752InteriorBandGeoCell

/-! The two omitted age-seven endpoints can lose only cells 0
and 255. Every other blocking witness is retained. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
open Finset Columns.Fanout
open scoped Classical
noncomputable section
set_option autoImplicit false

def removed (t : ℕ) (k : Key) : Prop :=
  t = 35 ∧ k.1.val = 7 ∧ (k.2.val = 0 ∨ k.2.val = 128)

def ends (t : ℕ) : Finset ℕ := if t = 35 then {0,255} else ∅

theorem endpoint {t : ℕ} {k : Key} (e : removed t k) :
    Grid.segment k ⊆ ends t := by
  obtain ⟨rfl,age,side⟩ := e
  rcases side with l | r
  · have eq : k = (7,0) := Prod.ext (Fin.ext age) (Fin.ext l)
    rw [eq]
    decide +kernel
  have eq : k = (7,128) := Prod.ext (Fin.ext age) (Fin.ext r)
  rw [eq]
  decide +kernel

variable {H : Type} (f : FrameOf) (p : Tapes H) (t : ℕ)

def occupied := univ.filter fun k : Key => present f p t k ∧ ¬ removed t k

theorem loss :
    ((Ico (0 : ℤ) 256).filter fun x => f.blocked p (t+2) 8 x).card ≤
      ((occupied f p t).biUnion Grid.segment).card + (if t = 35 then 2 else 0) := by
  let C := (Ico (0 : ℤ) 256).filter fun x => f.blocked p (t+2) 8 x
  have inj : Set.InjOn Int.toNat C := by
    intro x hx y hy eq
    have a := (mem_Ico.mp (mem_filter.mp hx).1).1
    have b := (mem_Ico.mp (mem_filter.mp hy).1).1
    omega
  have sub : C.image Int.toNat ⊆ (occupied f p t).biUnion Grid.segment ∪ ends t := by
    refine image_subset_iff.mpr fun z hz => ?_
    obtain ⟨h,blocked⟩ := mem_filter.mp hz
    obtain ⟨lo,hi⟩ := mem_Ico.mp h
    obtain ⟨k,here,mem⟩ := witness f p t lo hi blocked
    by_cases e : removed t k
    · exact mem_union_right _ (endpoint e mem)
    exact mem_union_left _ (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,here,e⟩,mem⟩)
  rw [← card_image_of_injOn inj]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  unfold ends
  split <;> simp

#print axioms loss
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
