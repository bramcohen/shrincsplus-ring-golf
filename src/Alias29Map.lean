import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-! The two weighted coordinates, with the quotient taken inside the carry. -/
namespace Alias29
set_option maxHeartbeats 1500000

def multiplicity (x y : ℕ) : ℕ :=
  if y < 312 then (if x < 960 then 745 else 820)
  else (if x < 960 then 820 else 828)

abbrev Input := Fin 4992 × Fin 2160 × Fin 4002
abbrev Position := Fin 992 × Fin 412
abbrev Cells := Fin 312698880 × Fin 138
abbrev Label (p : Position) := Fin 138 × Fin (multiplicity p.1 p.2)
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

def index (x y z : ℕ) : ℕ :=
  if y < 312 then
    if x < 960 then (y * 960 + x)*745 + z
    else 223142400 + (y * 32 + (x-960))*820 + z
  else
    if x < 960 then 231329280 + ((y-312)*960 + x)*820 + z
    else 310049280 + ((y-312)*32 + (x-960))*828 + z

def point (r : ℕ) : ℕ × ℕ × ℕ :=
  if r < 223142400 then (r/745%960, r/745/960, r%745)
  else if r < 231329280 then
    let d := r-223142400
    (960+d/820%32, d/820/32, d%820)
  else if r < 310049280 then
    let d := r-231329280
    (d/820%960,312+d/820/960,d%820)
  else
    let d := r-310049280
    (960+d/828%32,312+d/828/32,d%828)

theorem index_point (r : ℕ) (h : r < 312698880) :
    let p := point r
    p.1 < 992 ∧ p.2.1 < 412 ∧ p.2.2 < multiplicity p.1 p.2.1 ∧
    index p.1 p.2.1 p.2.2 = r := by
  dsimp only [point]
  split_ifs <;> dsimp only [multiplicity, index] <;> split_ifs <;> omega

theorem point_index (x y z : ℕ) (hx : x < 992) (hy : y < 412) (hz : z < multiplicity x y) :
    index x y z < 312698880 ∧ point (index x y z) = (x,y,z) := by
  unfold multiplicity at hz
  unfold index
  split_ifs at hz ⊢ <;> dsimp only [point] <;> split_ifs <;>
    simp only [Prod.mk.injEq] <;> omega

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
def position (i : Input) : Position := (positionEquiv i).1

private theorem label_cast (p : Position) (l : Label p) (q : Output)
    (h : q = ⟨p,l⟩) (e : q.1 = p) : Eq.mp (congrArg Label e) q.2 = l := by
  subst q
  rfl

def fiberEquiv (p : Position) : {i : Input // position i = p} ≃ Label p where
  toFun i := Eq.mp (congrArg Label i.property) (positionEquiv i.val).2
  invFun l := ⟨positionEquiv.symm ⟨p,l⟩, by simp [position]⟩
  left_inv := by
    rintro ⟨i,rfl⟩
    apply Subtype.ext
    exact positionEquiv.symm_apply_apply i
  right_inv l := by
    exact label_cast p l _ (positionEquiv.apply_symm_apply ⟨p,l⟩) (by simp)

theorem fiber_count (p : Position) :
    Fintype.card {i : Input // position i = p} = 138 * multiplicity p.1 p.2 := by
  rw [Fintype.card_congr (fiberEquiv p), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem physical_count (p : Position) :
    Fintype.card ({i : Input // position i = p} × Fin 16773) =
      multiplicity p.1 p.2 * 138 * 16773 := by
  rw [Fintype.card_prod, fiber_count, Fintype.card_fin, Nat.mul_comm 138]

private theorem split_values (a b u v : ℕ) :
    (∑ i : Fin (a+b), if i.val < a then u else v) = a*u + b*v := by
  rw [Fin.sum_univ_add]
  simp [Fin.val_castAdd, Fin.val_natAdd, show ∀ z : ℕ, ¬a + z < a from by omega]

theorem row_sum (f : ℕ → ℕ) (y : Fin 412) :
    (∑ x : Fin 992, f (multiplicity x y)) =
    if y.val < 312 then 960*f 745 + 32*f 820 else 960*f 820 + 32*f 828 := by
  unfold multiplicity
  by_cases hy : y.val < 312
  · simp only [if_pos hy, apply_ite f]
    exact split_values 960 32 _ _
  · simp only [if_neg hy, apply_ite f]
    exact split_values 960 32 _ _

theorem rectangle_sum (f : ℕ → ℕ) :
    (∑ y : Fin 412, ∑ x : Fin 992, f (multiplicity x y)) =
      299520*f 745 + 105984*f 820 + 3200*f 828 := by
  simp_rw [row_sum]
  have h := split_values 312 100 (960*f 745 + 32*f 820) (960*f 820 + 32*f 828)
  exact h.trans (by omega)

theorem total_count :
    (∑ y : Fin 412, ∑ x : Fin 992, multiplicity x y) = 29*4992*2160 := by
  exact (rectangle_sum id).trans (by decide)

theorem single_bound (x : Fin 992) (y : Fin 412) :
    multiplicity x y ≤ 29*36 := by
  unfold multiplicity
  split_ifs <;> decide

theorem row_bound (y : Fin 412) :
    (∑ x : Fin 992, multiplicity x y) ≤ 29*4992*6 := by
  refine le_trans (row_sum id y).le ?_
  split <;> decide

end Alias29

-- Paired timing sample of twenty modules.
