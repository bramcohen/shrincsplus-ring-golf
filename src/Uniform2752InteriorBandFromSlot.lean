import Uniform2752InteriorBandPhysicalColumn

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites
set_option autoImplicit false



section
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
end

def Alternate (w y : ℤ) (d : ℕ) : Prop := alt 0 (size d) (y-size d*w)

variable {w p y s x : ℤ} {rev : Bool} {d n : ℕ}

theorem from_slot (a : Alternate w y d) (r : reaches p n w) : Alternate p y (n+d) := by
  obtain ⟨z,lo,hi,e⟩ := a
  obtain ⟨u,hu,lt,eq⟩ := r
  have inc := size_pos d
  have m : same (size d * (size n * p + u)) (size d * w) := by
    unfold same at eq ⊢
    rw [Int.mul_emod,eq,← Int.mul_emod]
  refine ⟨size d*u+z,by nlinarith,?_,?_⟩
  · rw [size_add]
    nlinarith [mul_nonneg (show 0 ≤ size d by omega) (show 0 ≤ size n-u-1 by omega)]
  rw [size_add]
  rw [show size d * (size n * p + u) = size n * size d * p + size d * u by ring] at m
  unfold same at m e ⊢
  omega

theorem dest_bound (o : Origin rev s p) (a : Alternate w y d)
    (r : reaches p n w) (eq : n + d = 9) :
    1536 ≤ orient rev s y 9 % 2049 := by
  have h := from_slot a r
  rw [eq] at h
  exact band_ten o h

theorem at_root (b : Bool) (h : same y (w + 1024 + b.toNat)) : Alternate w y 0 := by
  refine ⟨b.toNat,by omega,?_,?_⟩
  · cases b <;> decide
  norm_num [same,size] at h ⊢
  omega

theorem outer (b : Bool) (h : same y (child w b.toNat + 1024 + (if b then -1 else 2))) :
    Alternate w y 1 := by
  refine ⟨2*(!b).toNat,by omega,?_,?_⟩
  · cases b <;> decide
  cases b <;> norm_num [same,size,child] at h ⊢ <;> omega

theorem marker (b : Bool) (lo : 0 ≤ x) (hi : x ≤ size n)
    (h : same y (size n * (4*w + 3*(!b).toNat) + 1024 + x)) :
    Alternate w y (n+2) := by
  refine ⟨size n * (3*(!b).toNat)+x,?_,?_,?_⟩
  · have := size_pos n
    cases b <;> norm_num <;> omega
  · rw [size_add]
    cases b <;> norm_num [show size 2 = 4 by rfl] <;> omega
  rw [size_add,show size 2 = 4 by rfl]
  rw [show size n * (4*w + 3*(!b).toNat) =
      size n * 4 * w + size n * (3*(!b).toNat) by ring] at h
  unfold same at h ⊢
  omega

end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
