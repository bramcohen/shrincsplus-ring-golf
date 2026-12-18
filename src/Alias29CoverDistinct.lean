import Alias29CoverRoots
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Many
open Finset Contacts Contacts.FrameOf _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
variable {H : Type} {f : FrameOf} {p : Tapes H} {t h : ℕ} {g : ℤ}
theorem few {i : ℕ} (hg : 0<g) (small : g*size h ≤ 1024) (hi : i < h) :
    1 ≤ g*size i ∧ g*size i ≤ 512 := by
  have p := Int.mul_pos hg (size_pos i)
  have d := Int.mul_le_mul_of_nonneg_left (size_mono (show i+1≤h by omega)) (by omega : 0≤g)
  rw [size_succ,mul_left_comm] at d
  omega
theorem later {i j : ℕ} {x y : ℤ} {a : H}
    (u : marker f p t g i x a) (v : marker f p t g j y a)
    (hg : 0<g) (small : g*size h ≤ 1024) (hi : i < j) (hj : j < h) : False := by
  obtain ⟨n,rfl⟩ : ∃ n, j=i+(n+1) := ⟨j-i-1,by omega⟩
  have e : g*size (i+(n+1))=2*size n*(g*size i) := by rw [splitSize];ring
  have m := few hg small hj
  obtain ⟨z,s,b,c,_⟩ := enclosure (advanceSite u.2.2 (n+1)) u.1 u.2.1
    (few hg small (hi.trans hj)).1 e
  exact altExclusion (a:=0) (b:=g*size (i+(n+1))) s (by omega) (by omega)
    ⟨y,v.1,v.2.1,v.2.2.symm⟩
theorem one {i j : ℕ} {x y : ℤ} {a : H}
    (u : marker f p t g i x a) (v : marker f p t g j y a)
    (hg : 0<g) (small : g*size h ≤ 1024) (hi : i < h) (hj : j < h) : i=j ∧ x=y := by
  have e : i=j := by
    rcases lt_trichotomy i j with l|l|l
    · exact (later u v hg small l hj).elim
    · exact l
    exact (later v u hg small l hi).elim
  subst j
  have := few hg small hi
  unfold marker FrameOf.atSite Geometry.same at u v
  exact ⟨rfl,by omega⟩
def fields (f : FrameOf) (p : Tapes H) (t h : ℕ) (g : ℤ) : Band (Mark H) where
  left m := L h m.i m.x
  right m := min (g*size h) ((2*m.x+1)*size (h-m.i-1))
  allowed m := m.i < h ∧ marker f p t g m.i m.x m.key
theorem disjoint {xs : List (Mark H)} {l r d N : ℤ} (hg : 0<g) (small : g*size h ≤ 1024)
    (tr : (fields f p t h g).Trail d N l r xs) :
    Function.Injective (fun j : Fin xs.length => (xs.get j).key) := by
  have u (j : Fin xs.length) := (Band.Trail.after _ tr _ (List.get_mem xs j)).1
  intro i j he
  apply Band.inject tr
  have a := (u i).2
  change (xs.get i).key = (xs.get j).key at he
  rw [he] at a
  obtain ⟨m,n⟩ := one a (u j).2 hg small (u i).1 (u j).1
  simp only [fields,m,n]
#print axioms disjoint
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Many
