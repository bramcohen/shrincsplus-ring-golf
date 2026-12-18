import Uniform2754OutsideTripleEdgePrefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000

private theorem before {A : Type} {D : Band A} {N l r : ℤ} {ys zs : List A} {z : A}
    (e : D.Trail 0 N l r (ys ++ z :: zs)) {a : A} (ha : a ∈ ys) : D.right a < D.right z := by
  induction ys generalizing l r with
  | nil => simp at ha
  | cons y ys ih =>
    cases e with
    | take u v t =>
      rcases List.mem_cons.mp ha with rfl | h
      · exact (Band.Trail.after _ t z (by simp)).2.2
      · exact ih t h

private theorem peel {A : Type} {D : Band A} {N l r : ℤ} {ys : List A} {z : A}
    (e : D.Trail 0 N l r (z :: ys)) : D.Trail 0 N r (D.right z) ys := by
  cases e with
  | take _ _ t => simpa using t

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {ys zs : List (Mark (Fin n))}
    {a z : Mark (Fin n)}

theorem insideDistinct (e : Complete f p t h (a :: (ys ++ z :: zs))) (hh : h ≤ 11) :
    (ys.map Mark.key).Nodup := by
  have nodup : (ys.map (profile f p t h).right).Nodup := by
    have q := Band.Trail.unique _ e
    rw [List.map_cons,List.nodup_cons,List.map_append,List.nodup_append] at q
    exact q.2.1
  have getMem (u : Mark (Fin n)) (hu : u ∈ ys) := (Band.Trail.after _ e u (by simp [hu])).1
  have noEnds (u : Mark (Fin n)) (hu : u ∈ ys) : ¬(u.x=0 ∨ u.x=size u.i) := by
    have rest := peel e
    ·
      have l : 0 < Cover.L h u.i u.x := by simpa [profile] using (Band.Trail.after _ rest u (by simp [hu])).2.1
      have r : R h u.i u.x < R h z.i z.x := before rest hu
      have sz := size_pos (h-u.i-1)
      have hi : u.i<h := (getMem u hu).1
      intro eq
      rcases eq with q|q
      · unfold Cover.L at l
        rw [q,mul_zero,zero_sub,neg_one_mul] at l
        omega
      · unfold R at r
        rw [q,add_mul,one_mul,←FrameOf.depthProduct hi] at r
        omega
  have same (u v : Mark (Fin n)) (hu : u∈ys) (hv : v∈ys) (eq : u.key=v.key) :
      (profile f p t h).right u=(profile f p t h).right v := by
    obtain ⟨a',a⟩ := getMem u hu
    obtain ⟨b',b⟩ := getMem v hv
    change u.i<h at a'
    change v.i<h at b'
    rw [eq] at a
    rcases lt_trichotomy u.i v.i with lt|el|gt
    · exact False.elim (noEnds u hu (reuse a b lt (by omega)).2)
    · rw [el] at a
      have x := sameTime a b (by omega)
      change R h u.i u.x=R h v.i v.x
      rw [el,x]
    · exact False.elim (noEnds v hv (reuse b a gt (by omega)).2)
  rw [List.nodup_iff_injective_get] at nodup ⊢
  intro i j eq
  let u : Fin ys.length := ⟨i.val,by simpa using i.isLt⟩
  let v : Fin ys.length := ⟨j.val,by simpa using j.isLt⟩
  have w := same (ys.get u) (ys.get v) (List.get_mem _ _) (List.get_mem _ _) (by simpa [u,v] using eq)
  have x := nodup (a₁:=⟨i.val,by simpa using i.isLt⟩) (a₂:=⟨j.val,by simpa using j.isLt⟩)
    (by simpa [u,v] using w)
  have hhx := congrArg Fin.val x
  exact Fin.ext hhx

#print axioms insideDistinct
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
