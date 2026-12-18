import Alias29ContactsEvents
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 200000
set_option maxRecDepth 1200
variable {a w : Path} {t n : ℕ}
theorem aliasStep (x y : Site) (b c : Bool) (e : AliasSite x y) :
    ∃ z : ℤ, Geometry.same z ((step x b).val-(step y c).val : ℤ) ∧ -2 ≤ z ∧ z ≤ 2 := by
  have bound (v : Bool) : v.toNat ≤ 1 := by cases v <;> decide
  have f := bound b
  have g := bound c
  have go (k : ℤ) (h : Geometry.same x.val ((y.val:ℤ)+k)) (r : k=1024 ∨ k=1025) :
      ∃ z : ℤ, Geometry.same z ((step x b).val-(step y c).val : ℤ) ∧ -2 ≤ z ∧ z ≤ 2 := by
    refine ⟨2*k-2049+(b.toNat:ℤ)-c.toNat,?_,?_⟩
    · change Int.ModEq 2049 _ _
      have eq (u : Site) (v : Bool) : Int.ModEq 2049 ((step u v).val:ℤ)
          (2*(u.val:ℤ)+v.toNat) := by
        unfold Int.ModEq step
        simp only [Int.natCast_emod,Int.natCast_add,Int.natCast_mul,Nat.cast_ofNat,Int.emod_emod]
      change Int.ModEq 2049 (x.val:ℤ) ((y.val:ℤ)+k) at h
      apply Int.ModEq.symm
      refine ((eq x b).sub (eq y c)).trans ?_
      refine (((h.mul_left 2).add_right (b.toNat:ℤ)).sub (Int.ModEq.refl _)).trans ?_
      rw [show 2*((y.val:ℤ)+k)+b.toNat-(2*y.val+c.toNat)=
          (2*k-2049+(b.toNat:ℤ)-c.toNat)+2049 by ring]
      exact Int.modEq_iff_dvd.mpr (by unfold Int.ModEq at *;ring_nf;simp)
    · clear h; omega
  rcases e with h|h
  · exact go 1024 h (.inl rfl)
  · exact go 1025 h (.inr rfl)
theorem shiftAlias (e : AliasSite (a.site t) (w.site t)) :
    ∃ z : ℤ, Geometry.same z ((a.site (t+1)).val-(w.site (t+1)).val : ℤ) ∧ -2 ≤ z ∧ z ≤ 2 := by
  rw [a.follows,w.follows]
  exact aliasStep _ _ _ _ e
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
