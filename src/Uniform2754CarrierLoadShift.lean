import Uniform2754HighSourceRollingRecurrence

/-! Factor a projected physical roll by the reuse count and the increase
in load. The increase depends only on the block and the reuse count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
open scoped Classical
noncomputable section

def increase (w : Block) (t : ℕ) :=
  w.departures-(t-w.returns)+(w.marks-w.returns)

def shiftPrice (e : Bool) (w : Block) (i t d : ℕ) :=
  if i=w.survivors ∧ w.returns ≤ t ∧ t-w.returns ≤ w.departures ∧ increase w t = d then
    localFee e w t / (w.k.factorial : ℚ) else 0

theorem shift_advance (e : Bool) {w : Block} (valid : w.valid)
    (p : Census) (d : ℕ) (Z : Finset Census)
    (slice : ∀ z, z ∈ Z ↔ z.load = p.load+d)
    (j l : ℕ) (hj : j ≤ p.b) (hl : l ≤ p.c+p.d) :
    (∑ z ∈ Z, advance e w p z j l / (z.centers.factorial : ℚ)) =
      shiftPrice e w p.centers (j+l) d := by
  have iff : (admissible w p j l ∧ changed e w p j l ∈ Z) ↔
      (p.centers=w.survivors ∧ w.returns ≤ j+l ∧ j+l-w.returns ≤ w.departures ∧
       increase w (j+l)=d) := by
    rw [slice]
    constructor
    · rintro ⟨h,eq⟩
      rw [conservation valid h,add_assoc] at eq
      exact ⟨h.1,h.2.2.2.1,h.2.2.2.2,Nat.add_left_cancel eq⟩
    · rintro ⟨hc,hr,hd,rfl⟩
      have h : admissible w p j l := ⟨hc,hj,hl,hr,hd⟩
      exact ⟨h,by rw [conservation valid h,add_assoc,increase]⟩
  rw [shiftPrice]
  by_cases h : admissible w p j l ∧ changed e w p j l ∈ Z
  · rw [if_pos (iff.mp h)]
    rw [sum_eq_single_of_mem _ h.2]
    · rw [advance,if_pos ⟨h.1,rfl⟩]
      rfl
    · intro z _ ne
      simp [advance,Ne.symm ne]
  · rw [if_neg (mt iff.mpr h)]
    refine sum_eq_zero fun z hz => ?_
    have no : ¬ (admissible w p j l ∧ changed e w p j l = z) :=
      fun a => h ⟨a.1,a.2.symm ▸ hz⟩
    rw [advance,if_neg no,zero_div]

theorem shift_lane (e : Bool) {w : Block} (valid : w.valid)
    (p : Census) (d : ℕ) (Z : Finset Census)
    (slice : ∀ z, z ∈ Z ↔ z.load = p.load+d) :
    (∑ z ∈ Z, lane e w p z / (z.centers.factorial : ℚ)) =
      ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
        reuse p.b p.c p.d j l * shiftPrice e w p.centers (j+l) d := by
  simp only [lane,div_eq_mul_inv,sum_mul,mul_assoc]
  simp only [← div_eq_mul_inv]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [← mul_sum,shift_advance e valid p d Z slice j l (by simpa using hj) (by simpa using hl)]

def menuPrice (e : Bool) (ws : List Block) (i t d : ℕ) :=
  (ws.map fun w => shiftPrice e w i t d).sum

theorem shift_menu (e : Bool) (ws : List Block) (valid : ∀ w ∈ ws, w.valid)
    (p : Census) (d : ℕ) (Z : Finset Census)
    (slice : ∀ z, z ∈ Z ↔ z.load = p.load+d) :
    (∑ z ∈ Z, (ws.map fun w => lane e w p z).sum / (z.centers.factorial : ℚ)) =
      ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
        reuse p.b p.c p.d j l * menuPrice e ws p.centers (j+l) d := by
  induction ws with
  | nil => simp [menuPrice]
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,add_div,sum_add_distrib]
    rw [shift_lane e (valid w (by simp)) p d Z slice,ih (fun v hv => valid v (by simp [hv]))]
    simp only [menuPrice,List.map_cons,List.sum_cons,mul_add,sum_add_distrib]

#print axioms shift_menu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
