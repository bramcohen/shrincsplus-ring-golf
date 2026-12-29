import Uniform2752InteriorBandArcs
import Alias29Geometry

/-! Direct first-root markers and their lifted intervals at offsets
10 through 13. Prices below use the endpoint discount. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def donors : Finset Arc :=
  {(0,0),(0,1),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(2,4),
    (3,0),(3,8),(4,0),(4,16),(5,0),(5,32)}

def far (x : Arc) : Prop := x.2.val = 0
def near (x : Arc) : Prop := x.2.val = 2^x.1.val
def mid (x : Arc) : Prop := ¬far x ∧ ¬near x
instance (x : Arc) : Decidable (far x) := by unfold far; infer_instance
instance (x : Arc) : Decidable (near x) := by unfold near; infer_instance
instance (x : Arc) : Decidable (mid x) := by unfold mid; infer_instance

theorem donors_iff : ∀ x : Arc,
    x ∈ donors ↔ x ∈ arcs ∧ (far x ∨ near x ∨ x.1.val ≤ 2) := by
  decide +kernel

def left (n : ℕ) (x : Arc) : ℤ := (2*(x.2.val:ℤ)-1) * size (n-2-x.1.val)
def right (n : ℕ) (x : Arc) : ℤ := (2*(x.2.val:ℤ)+1) * size (n-2-x.1.val)

def Hit (n : ℕ) (y : ℤ) (x : Arc) : Prop :=
  n ≤ x.1.val+11 ∧ ∃ z, left n x ≤ z ∧ z < right n x ∧ same z y

theorem hit_of_reaches {n : ℕ} {x : Arc} {y : ℤ} (hn : 10 ≤ n) (lag : n ≤ x.1.val+11)
    (h : reaches (1024+x.2.val) (n-1-x.1.val) y) : Hit n y x := by
  rw [show n-1-x.1.val = (n-2-x.1.val)+1 by omega] at h
  obtain ⟨z,l,r,e⟩ := lift h
  exact ⟨lag,z,by unfold left; linarith,by unfold right; linarith,e⟩

theorem far_left : ∀ x ∈ donors, far x → lo x = 0 := by decide +kernel
theorem near_right : ∀ x ∈ donors, near x → hi x = 128 := by decide +kernel

variable {S : Finset Arc}

theorem far_one (h : Minimal S) (sub : S ⊆ donors) :
    (S.filter far).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨hx,fx⟩ := mem_filter.mp hx
  obtain ⟨hy,fy⟩ := mem_filter.mp hy
  have e := (far_left x (sub hx) fx).trans (far_left y (sub hy) fy).symm
  by_contra ne
  exact e.not_lt (h.strict hx hy ne e.le).1

theorem near_one (h : Minimal S) (sub : S ⊆ donors) :
    (S.filter near).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨hx,fx⟩ := mem_filter.mp hx
  obtain ⟨hy,fy⟩ := mem_filter.mp hy
  have e := (near_right x (sub hx) fx).trans (near_right y (sub hy) fy).symm
  by_contra ne
  rcases le_total (lo x) (lo y) with l|l
  · exact e.not_lt (h.strict hx hy ne l).2
  exact e.symm.not_lt (h.strict hy hx (Ne.symm ne) l).2

#print axioms donors_iff
#print axioms hit_of_reaches
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
