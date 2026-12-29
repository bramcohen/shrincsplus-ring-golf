import Uniform2752InteriorBandRoll

/-! The initial residue lies in the allowed slice for the whole
joint path, including both signs of the noncenter guard offsets. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Target
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BandSites
set_option autoImplicit false

variable (w : Target) (s : ℕ) (y : ℤ)

theorem ordinary_start {t d : ℕ} (hs : 9 ≤ s) (eq : t+d = s) (le : d ≤ 9)
    (a : Alternate (w.pos t).val y d) : 1024 ≤ w.start s y ∧ w.start s y ≤ 1536 := by
  have r := tapeReach w.pos w.dir w.follows (s-9) (9-d)
  rw [show s-9+(9-d) = t by omega] at r
  have al := from_slot a r
  rw [show 9-d+d = 9 by omega] at al
  obtain ⟨z,lo,hi,e⟩ := al
  unfold start
  norm_num [size,same] at e hi
  omega

theorem guard_start (hs : 9 ≤ s)
    (offset : ∃ z : ℤ, 512 ≤ z ∧ z ≤ 1537 ∧ same y ((w.pos s).val + z)) :
    512 ≤ w.start s y ∧ w.start s y ≤ 2048 := by
  obtain ⟨z,lo,hi,e⟩ := offset
  have r := tapeReach w.pos w.dir w.follows (s-9) 9
  rw [Nat.sub_add_cancel hs] at r
  obtain ⟨v,hv,lt,eq⟩ := r
  unfold start
  norm_num [same,size] at e eq lt
  omega

theorem normal {j : Slot} {b : Site} (h : w.Realizes j b)
    (late : j.val + 10 ≤ b.role.date) (plain : b.role ≠ .guard) :
    1024 ≤ w.start b.role.date b.point.val ∧ w.start b.role.date b.point.val ≤ 1536 := by
  unfold Realizes at h
  cases e : b.role <;> rw [e,Role.date] at late <;> rw [e] at h
  · rename_i t
    exact w.ordinary_start _ _ (by simp only [Role.date]; omega) (t := t.val) (d := 0)
      rfl (by decide) (at_root _ h)
  · rename_i t
    apply w.ordinary_start (t.val+1) _ (by omega) (t := t.val) (d := 1)
      rfl (by decide)
    apply outer (w.dir t.val)
    dsimp only at h
    rw [w.follows] at h
    simpa [child] using h
  · rename_i t i
    obtain ⟨x,l,u,ex⟩ := h
    exact w.ordinary_start _ _ (by simp only [Role.date]; omega) (t := t.val) (d := i.val+2)
      (by simp only [Role.date]; omega) (by omega) (marker _ l u ex)
  · rename_i t i
    change t = j at h
    subst t
    omega
  · rename_i t
    exact w.ordinary_start _ _ (by simp only [Role.date]; omega) (t := t.val) (d := 0)
      rfl (by decide) (at_root _ h)
  · contradiction

#print axioms normal
#print axioms guard_start
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Target
