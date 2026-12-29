import Uniform2752InteriorBandFromSlot

/-! Use the target path to certify the offset-ten side condition
uniformly over all four ordinary contact roles. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites
set_option autoImplicit false


structure Target where
  pos : ℕ → Fin 2049
  dir : ℕ → Bool
  follows : ∀ i, pos (i+1) =
    ⟨(2*(pos i).val+(dir i).toNat)%2049, Nat.mod_lt _ (by decide)⟩

namespace Target
variable (w : Target)

def sibling (j : ℕ) := child (w.pos j).val (!(w.dir j)).toNat

theorem origin (j : ℕ) : Origin (!(w.dir j)) (w.sibling j) (w.pos (j+1)).val := by
  rw [w.follows]
  simpa [sibling,child] using sibling_origin (w.dir j) (w.pos j).val

def Realizes (j : Slot) (b : Site) : Prop :=
  match b.role with
  | .arrival t => same b.point.val ((w.pos t.val).val + 1024 + (w.dir t.val).toNat : ℤ)
  | .direct t => same b.point.val ((w.pos t.val).val + 1024 + (!(w.dir t.val)).toNat : ℤ)
  | .outer t => same b.point.val ((w.pos (t.val+1)).val + 1024 +
      (if w.dir t.val then -1 else 2) : ℤ)
  | .marker t i => ∃ x : ℤ, 0 ≤ x ∧ x ≤ size i.val ∧
      same b.point.val (size i.val * (4*(w.pos t.val).val + 3*(!(w.dir t.val)).toNat) + 1024 + x)
  | .first t _ => t = j
  | .guard => True

theorem offset_ten {j : Slot} (early : j.val ≤ 27) {b : Site} (h : w.Realizes j b)
    (date : b.role.date-j.val = 10) :
    1536 ≤ coord (!(w.dir j.val)) (w.sibling j.val) 10 b := by
  have fromRoot (t d : ℕ) (eq : t + d = j.val + 10) (le : d ≤ 9)
      (a : Alternate (w.pos t).val b.point.val d) :
      1536 ≤ coord (!(w.dir j.val)) (w.sibling j.val) 10 b := by
    have r := tapeReach w.pos w.dir w.follows (j.val+1) (9-d)
    rw [show j.val+1+(9-d) = t by omega] at r
    exact dest_bound (w.origin j.val) a r (by omega)
  unfold Realizes at h
  cases e : b.role <;> rw [e,Role.date] at date <;> rw [e] at h
  · rename_i t
    exact fromRoot t.val 0 (by omega) (by decide) (at_root _ h)
  · rename_i t
    apply fromRoot t.val 1 (by omega) (by decide)
    apply outer (w.dir t.val)
    dsimp only at h
    rw [w.follows] at h
    simpa [child] using h
  · rename_i t i
    obtain ⟨x,l,u,e⟩ := h
    exact fromRoot t.val (i.val+2) (by omega) (by omega) (marker _ l u e)
  · rename_i t i
    change t = j at h
    subst t
    omega
  · rename_i t
    exact fromRoot t.val 0 (by omega) (by decide) (at_root _ h)
  · omega

#print axioms offset_ten
end Target
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns
