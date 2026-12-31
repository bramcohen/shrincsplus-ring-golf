import Alias29Map
namespace Alias29.U2754.MapP
set_option maxHeartbeats 1500000
abbrev Input (h : ℕ) := Fin 4992 × Fin 2160 × Fin (29*h)
abbrev Cells (h : ℕ) := Fin 312698880 × Fin h
abbrev Label (h : ℕ) (p : Position) := Fin h × Fin (multiplicity p.1 p.2)
abbrev Output (h : ℕ) := Σ p : Position, Label h p
def flatten (h : ℕ) (i : Input h) : Cells h :=
 (⟨(i.2.2.val % 29)*10782720 + i.2.1.val*4992 + i.1.val, by omega⟩,
  ⟨i.2.2.val / 29, by omega⟩)
def unflatten (h : ℕ) (r : Cells h) : Input h :=
 (⟨r.1.val % 4992, by omega⟩, ⟨r.1.val / 4992 % 2160, by omega⟩,
  ⟨29*r.2.val + r.1.val / 10782720, by omega⟩)
def flatEquiv (h : ℕ) : Input h ≃ Cells h where
 toFun := flatten h
 invFun := unflatten h
 left_inv i := by
  apply Prod.ext
  · apply Fin.ext; simp only [flatten, unflatten]; omega
  apply Prod.ext <;> apply Fin.ext <;> simp only [flatten, unflatten] <;> omega
 right_inv r := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [flatten, unflatten] <;> omega
def expand (h : ℕ) (r : Cells h) : Output h :=
 let p := point r.1
 let hp := index_point r.1 r.1.isLt
 ⟨(⟨p.1,hp.1⟩,⟨p.2.1,hp.2.1⟩), r.2, ⟨p.2.2,hp.2.2.1⟩⟩
def contract (h : ℕ) (p : Output h) : Cells h :=
 (⟨index p.1.1 p.1.2 p.2.2,
   (point_index _ _ _ p.1.1.isLt p.1.2.isLt p.2.2.isLt).1⟩, p.2.1)
theorem output_ext (h : ℕ) (p q : Output h)
  (hv : (p.1.1.val,p.1.2.val,p.2.2.val) = (q.1.1.val,q.1.2.val,q.2.2.val))
  (hf : p.2.1 = q.2.1) : p = q := by
 rcases p with ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,f,⟨z,hz⟩⟩
 rcases q with ⟨⟨⟨u,hu⟩,⟨v,hv'⟩⟩,g,⟨w,hw⟩⟩
 simp only [Prod.mk.injEq] at hv
 obtain ⟨rfl,rfl,rfl⟩ := hv
 cases hf
 rfl
def rectangleEquiv (h : ℕ) : Cells h ≃ Output h where
 toFun := expand h
 invFun := contract h
 left_inv r := Prod.ext (Fin.ext (index_point r.1 r.1.isLt).2.2.2) rfl
 right_inv p := output_ext h _ _
  (point_index _ _ _ p.1.1.isLt p.1.2.isLt p.2.2.isLt).2 rfl
def positionEquiv (h : ℕ) : Input h ≃ Output h := (flatEquiv h).trans (rectangleEquiv h)
end Alias29.U2754.MapP
