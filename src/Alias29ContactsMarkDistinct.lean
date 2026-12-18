import Alias29ContactsFrontier
namespace Short2755.Primary.RootGame.Alias29.Contacts.FrameOf
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 8500
variable {H : Type} {f : FrameOf} {p : Tapes H} {t : ℕ}
theorem reachFrom {x y z : ℤ} {n : ℕ} (a : Geometry.same x y) (r : reaches x n z) :
    reaches y n z := by
  obtain ⟨w,h,l,e⟩ := r
  refine ⟨w,h,l,Eq.trans ?_ e⟩
  unfold Geometry.same at *
  rw [Int.add_emod,Int.mul_emod,←a,←Int.mul_emod,←Int.add_emod]

theorem advanceSite {i : ℕ} {z : ℤ} {a : H} (e : f.atSite i (p.pos a (t+i)) z) (n : ℕ) :
    reaches z n (orient f.reverse f.site.val (p.pos a (t+(i+n))).val (i+n)) := by
  rw [←Nat.add_assoc]
  exact reachFrom e (orientReach _ _ _ (tapeReach (p.pos a) (p.dir a) (p.follows a) (t+i) n))

theorem noLater {i j : ℕ} {x y : ℤ} {a : H}
    (u : f.marker p t i x a) (v : f.marker p t j y a) (l : i < j) (h : j ≤ 9) : False := by
  obtain ⟨d,rfl⟩ : ∃ d, j = i+(d+1) := ⟨j-i-1,by omega⟩
  exact wholeUnique (advanceSite u.2.2 (d+1)) u.1 u.2.1 h ⟨y,v.1,v.2.1,v.2.2.symm⟩

theorem oneMark {i j : ℕ} {x y : ℤ} {a : H}
    (u : f.marker p t i x a) (v : f.marker p t j y a) (l : i ≤ 9) (h : j ≤ 9) :
    i=j ∧ x=y := by
  have e : i=j := by
    rcases lt_trichotomy i j with d|d|d
    · exact (noLater u v d h).elim
    · exact d
    exact (noLater v u d l).elim
  subst j
  have d := size_mono l
  change size i ≤ 512 at d
  have a := u.2.2
  have b := v.2.2
  have c := u.1
  have c' := v.1
  have m := u.2.1
  have n := v.2.1
  unfold atSite Geometry.same at a b
  exact ⟨rfl,by omega⟩

theorem siteUnique {i : ℕ} {x y : Site} {z : ℤ}
    (u : f.atSite i x z) (v : f.atSite i y z) : x=y := by
  apply Fin.ext
  cases e : f.reverse <;> simp only [atSite,Geometry.same,orient,e,Bool.false_eq_true,if_false,if_true]
    at u v <;> omega

theorem injectiveMarks {I : Type} (i : I → ℕ) (x : I → ℤ) (a : I → H)
    (m : ∀ w, f.marker p t (i w) (x w) (a w))
    (lim : ∀ w, i w ≤ 9) (inj : Function.Injective (fun w => (i w,x w))) :
    Function.Injective a := by
  intro b c e
  have w := m b
  rw [e] at w
  obtain ⟨l,r⟩ := oneMark w (m c) (lim b) (lim c)
  exact inj (Prod.ext l r)
#print axioms injectiveMarks
end
end Short2755.Primary.RootGame.Alias29.Contacts.FrameOf
