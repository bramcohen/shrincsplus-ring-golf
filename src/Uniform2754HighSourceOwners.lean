import Uniform2754HighSourceContinue
import Alias29CoverAlias
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
variable {H : Type} [DecidableEq H] {xs : List (Cover.Mark H)} {f : FrameOf} {p : Tapes H} {t h : ℕ}

def owners (xs : List (Cover.Mark H)) := xs.toFinset.image Cover.Mark.key

def firstOf (xs : List (Cover.Mark H)) (a : H) (z : Cover.Mark H) :=
  z ∈ xs ∧ z.key=a ∧ ∀ y ∈ xs, y.key=a → z.i ≤ y.i

theorem pick (xs : List (Cover.Mark H)) (a : H) (ha : a∈owners xs) :
    ∃ z, firstOf xs a z := by
  obtain ⟨y,hy,ky⟩ := mem_image.mp ha
  let L := xs.toFinset.filter (fun z => z.key=a)
  have hh : L.Nonempty := ⟨y,mem_filter.mpr ⟨hy,ky⟩⟩
  obtain ⟨z,hz,sm⟩ := exists_min_image L Cover.Mark.i hh
  obtain ⟨m,e⟩ := mem_filter.mp hz
  exact ⟨z,List.mem_toFinset.mp m,e,fun y g b =>
    sm y (mem_filter.mpr ⟨List.mem_toFinset.mpr g,b⟩)⟩

def heads (xs : List (Cover.Mark H)) (a : H) :=
  if u : a∈owners xs then (pick xs a u).choose else ⟨0,0,a⟩

theorem headSpec (a : H) (ha : a∈owners xs) : firstOf xs a (heads xs a) := by
  rw [heads,dif_pos ha]
  exact (pick xs a ha).choose_spec

theorem owns {z : Cover.Mark H} (m : z∈xs) : z.key∈owners xs :=
  mem_image.mpr ⟨z,List.mem_toFinset.mpr m,rfl⟩

def returns (xs : List (Cover.Mark H)) (a : H) :=
  ∃ z ∈ xs, z.key=a ∧ (heads xs a).i < z.i

theorem atMostTwo (e : Cover.Complete f p t h xs) (hh : h≤11)
    (a : H) (ha : a∈owners xs) (m : Cover.Mark H) (hm : m ∈ xs) (key : m.key=a) :
    m=heads xs a ∨
      (returns xs a ∧ m.i=10 ∧ ((heads xs a).x=0 ∨ (heads xs a).x=size (heads xs a).i)) := by
  obtain ⟨inH,kh,sm⟩ := headSpec a ha
  have a₁ := (Cover.Band.Trail.after _ e _ inH).1.2
  have b := (Cover.Band.Trail.after _ e _ hm).1
  have hi : m.i<h := b.1
  have b₁ := b.2
  rw [key] at b₁
  rw [kh] at a₁
  rcases (sm m hm key).eq_or_lt with q|q
  · rw [q] at a₁
    have u := Cover.sameTime a₁ b₁ (by omega)
    left
    have eqMark (z w : Cover.Mark H) (i : z.i=w.i) (x : z.x=w.x) (k : z.key=w.key) : z=w := by
      cases z;cases w;simp_all
    exact eqMark _ _ q.symm u.symm (key.trans kh.symm)
  exact Or.inr ⟨⟨m,hm,key,q⟩,Cover.reuse a₁ b₁ q (by omega)⟩

theorem returnInfo (e : Cover.Complete f p t h xs) (hh : h≤11) (a : H) (u : returns xs a) :
    (heads xs a).i < 10 ∧ h=11 ∧ 12≤xs.length ∧
      ((heads xs a).x=0 ∨ (heads xs a).x=size (heads xs a).i) := by
  obtain ⟨m,hm,key,q⟩ := u
  have ha := owns hm
  rw [key] at ha
  rcases atMostTwo e hh a ha m hm key with d|⟨_,late,side⟩
  · rw [d] at q;omega
  have hi : m.i<h := (Cover.Band.Trail.after _ e _ hm).1.1
  have cost := Cover.levels e hh m hm
  exact ⟨by omega,by omega,by omega,side⟩
#print axioms returnInfo
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
