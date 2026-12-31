import Alias29Map
namespace Alias29.U2754
set_option maxHeartbeats 1500000
abbrev Input := Fin 4992 × Fin 2160 × Fin 4379
abbrev Cells := Fin 312698880 × Fin 151
abbrev Label (p : Position) := Fin 151 × Fin (multiplicity p.1 p.2)
abbrev Output := Σ p : Position, Label p
def flatten (i : Input) : Cells :=
 (⟨(i.2.2.val % 29)*10782720 + i.2.1.val*4992 + i.1.val, by omega⟩,
  ⟨i.2.2.val / 29, by omega⟩)
def unflatten (r : Cells) : Input :=
 (⟨r.1.val % 4992, by omega⟩, ⟨r.1.val / 4992 % 2160, by omega⟩,
  ⟨29*r.2.val + r.1.val / 10782720, by omega⟩)
def flatEquiv : Input ≃ Cells where
 toFun := flatten
 invFun := unflatten
 left_inv i := by
  apply Prod.ext
  · apply Fin.ext; simp only [flatten, unflatten]; omega
  apply Prod.ext <;> apply Fin.ext <;> simp only [flatten, unflatten] <;> omega
 right_inv r := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [flatten, unflatten] <;> omega
def expand (r : Cells) : Output :=
 let p := point r.1
 let h := index_point r.1 r.1.isLt
 ⟨(⟨p.1,h.1⟩,⟨p.2.1,h.2.1⟩), r.2, ⟨p.2.2,h.2.2.1⟩⟩
def contract (p : Output) : Cells :=
 (⟨index p.1.1 p.1.2 p.2.2,
   (point_index _ _ _ p.1.1.isLt p.1.2.isLt p.2.2.isLt).1⟩, p.2.1)
theorem output_ext (p q : Output)
  (h : (p.1.1.val,p.1.2.val,p.2.2.val) = (q.1.1.val,q.1.2.val,q.2.2.val))
  (hf : p.2.1 = q.2.1) : p = q := by
 rcases p with ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,f,⟨z,hz⟩⟩
 rcases q with ⟨⟨⟨u,hu⟩,⟨v,hv⟩⟩,g,⟨w,hw⟩⟩
 simp only [Prod.mk.injEq] at h
 obtain ⟨rfl,rfl,rfl⟩ := h
 cases hf
 rfl
def rectangleEquiv : Cells ≃ Output where
 toFun := expand
 invFun := contract
 left_inv r := Prod.ext (Fin.ext (index_point r.1 r.1.isLt).2.2.2) rfl
 right_inv p := output_ext _ _
  (point_index _ _ _ p.1.1.isLt p.1.2.isLt p.2.2.isLt).2 rfl
def positionEquiv : Input ≃ Output := flatEquiv.trans rectangleEquiv
end Alias29.U2754
