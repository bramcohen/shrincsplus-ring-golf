import Uniform2752InteriorBandPhysicalColumn

/-! At the tenth turn, an ordinary position in the nine-turn
target frame is in the upper interval of the sibling frame. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites
set_option autoImplicit false

variable {s y p : ℤ} {rev : Bool}

/-- The target child has oriented coordinate one at the moment
the frame is started. -/
def Origin (rev : Bool) (s p : ℤ) := same (orient rev s p 0) 1

theorem sibling_origin (b : Bool) (x : ℤ) :
    Origin (!b) (child x (!b).toNat) (child x b.toNat) := by
  cases b <;> norm_num [Origin,same,orient,child,size]

theorem band_ten (o : Origin rev s p) (atNine : alt 0 512 (y - size 9 * p)) :
    1536 ≤ orient rev s y 9 % 2049 := by
  obtain ⟨z,l,h,e⟩ := atNine
  cases rev <;> norm_num [Origin,same,orient,size] at o e ⊢ <;> omega

/-- A and D, the outer contact, and the exterior quarter for
markers from a younger slot. The suffix u has exactly nine bits. -/
inductive Position (u : ℤ) : ℤ → Prop where
  | initial : Position u u
  | adjacent : Position u (u+1)
  | outerEven : u % 2 = 0 → Position u (u+2)
  | outerOdd : u % 2 = 1 → Position u (u-1)
  | quarter (n : ℕ) (hn : n ≤ 7) (bit : ℤ) (hb : 0 ≤ bit ∧ bit ≤ 1)
      (x : ℤ) (hx : 0 ≤ x ∧ x ≤ size n) :
      Position u (4*size n*(u/(4*size n)) + 3*bit*size n + x)

theorem Position.range {u z : ℤ} (h : Position u z) (lo : 0 ≤ u) (hi : u < 512) :
    0 ≤ z ∧ z ≤ 512 := by
  cases h with
  | quarter n hn b hb x hx =>
    interval_cases n <;> norm_num [size] at hx ⊢ <;> omega
  | _ => omega

theorem position_ten (o : Origin rev s p) {u z : ℤ} (hu : 0 ≤ u ∧ u < 512)
    (pos : Position u z) (site : same (1024+z) (y - size 9*p)) :
    1536 ≤ orient rev s y 9 % 2049 :=
  band_ten o ⟨z,(pos.range hu.1 hu.2).1,(pos.range hu.1 hu.2).2,site⟩

#print axioms sibling_origin
#print axioms position_ten
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
