import Uniform2752InteriorBandTarget

/-! Construct physical point coordinates for all nonguard roles.
The first marker uses the inverse of the sibling orientation. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites
set_option autoImplicit false



def point (z : ℤ) : Fin 2049 := ⟨(z%2049).toNat, by omega⟩

theorem point_same (z : ℤ) : same (point z).val z := by
  unfold same point
  dsimp
  omega

namespace Target
variable (w : Target)

def firstPoint (j : Slot) (i : Fin 9) (x : ℕ) : Fin 2049 :=
  let base := size i.val * w.sibling j.val
  point (if !(w.dir j.val) then base + (size i.val - 1) - (1024+x)
    else base + (1024+x))

def position (r : Role) (x : ℕ) : Fin 2049 :=
  match r with
  | .arrival t => point ((w.pos t.val).val + 1024 + (w.dir t.val).toNat)
  | .direct t => point ((w.pos t.val).val + 1024 + (!(w.dir t.val)).toNat)
  | .outer t => point ((w.pos (t.val+1)).val + 1024 + (if w.dir t.val then -1 else 2))
  | .marker t i => point (size i.val * (4*(w.pos t.val).val + 3*(!(w.dir t.val)).toNat) + 1024 + x)
  | .first t i => w.firstPoint t i x
  | .guard => point x

def site (r : Role) (x : ℕ) (h : r.date ≤ 45) : Site := ⟨r,w.position r x,h⟩

def Valid (j : Slot) (r : Role) (x : ℕ) : Prop :=
  match r with
  | .marker _ i => x ≤ 2^i.val
  | .first t i => t = j ∧ x ≤ 2^i.val
  | _ => True

theorem realizes_site {r : Role} {j : Slot} {x : ℕ} (h : r.date ≤ 45) (val : Valid j r x) :
    w.Realizes j (w.site r x h) := by
  cases r with
  | direct t | outer t | arrival t => exact point_same _
  | guard => trivial
  | first t i => exact val.1
  | marker t i =>
    change x ≤ 2^i.val at val
    exact ⟨x,by omega,by unfold size; exact_mod_cast val,point_same _⟩

theorem first_point (t : Slot) (i : Fin 9) (x : ℕ) :
    same (orient (!(w.dir t.val)) (w.sibling t.val) (w.firstPoint t i x).val i.val) (1024+x) := by
  unfold firstPoint
  dsimp only
  split
  · rename_i e
    rw [orient,if_pos e]
    have h := point_same (size i.val * w.sibling t.val + (size i.val-1) - (1024+x))
    unfold same at h ⊢
    omega
  rename_i e
  rw [orient,if_neg e]
  have h := point_same (size i.val * w.sibling t.val + (1024+x))
  unfold same at h ⊢
  omega

#print axioms realizes_site
#print axioms first_point
end Target
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
