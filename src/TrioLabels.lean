import TrioRuns
namespace Short2755.Primary.Trio.Joint
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

-- Read every marked edge from one absolute label. No condition on
-- unmarked edges is imposed, even between consecutive returns.
def marked (tail label : ℕ) : List Mark → Prop
  | [] => True
  | t::l => label / size tail l / 2 % 2049 = t.parent.val ∧
      label / size tail l % 2 = t.bit.val ∧ marked tail label l

theorem positive {tail : ℕ} (ht : 0 < tail) (l : List Mark) : 0 < size tail l := by
  induction l with
  | nil => exact ht
  | cons t l ih => rw [size]; unfold Mark.L; positivity

theorem next {a : ℕ} {t : Mark} (p : a/2%2049 = t.parent.val) (b : a%2 = t.bit.val) :
    a % 2049 = t.after := by
  unfold Mark.after
  rw [←p,←b]
  omega

theorem readBack {tail x : ℕ} (ht : 0 < tail) (l : List Mark) (h : marked tail x l) :
    x % size tail l ∈ runs tail (x / size tail l % 2049) l := by
  induction l with
  | nil => exact mem_range.mpr (Nat.mod_lt _ ht)
  | cons t l ih =>
    rw [marked] at h
    obtain ⟨hp,hb,hl⟩ := h
    have hz := ih hl
    rw [next hp hb] at hz
    let u := x / size tail l
    have pos : 0 < t.L := by unfold Mark.L; positivity
    have eq : x%size tail (t::l) =
        (2*(u/2%t.L)+t.bit.val)*size tail l + x%size tail l := by
      rw [size,Nat.mul_comm (2*t.L),Nat.mod_mul]
      change _ + _ * (u % (2*t.L)) = _
      rw [Nat.mod_mul (a:=2),show u%2=t.bit.val from hb]
      ring
    rw [eq]
    apply enterRuns _ _ _ _ (Nat.mod_lt _ pos) _ hz
    have div : x / size tail (t::l) = u/2/t.L := by
      unfold u
      rw [size,Nat.div_div_eq_div_mul _ 2,Nat.div_div_eq_div_mul,Nat.mul_comm]
    rw [div,←Nat.mod_add_mod,Nat.mod_mul_mod,Nat.mod_add_mod,Nat.mul_comm,Nat.div_add_mod]
    exact hp

theorem enterOther {tail x : ℕ} (ht : 0 < tail) (origin : Fin 16) (t : Mark) (l : List Mark)
    (hx : x < 16 * size tail (t::l)) (diff : x / size tail (t::l) ≠ origin.val)
    (h : marked tail x (t::l)) : x ∈ firstRuns tail origin t l := by
  rw [marked] at h
  obtain ⟨hp,hb,hl⟩ := h
  have hz := readBack ht l hl
  rw [next hp hb] at hz
  let v := x/size tail l/2
  have pos : 0 < t.L := by unfold Mark.L; positivity
  have e : x/size tail (t::l) = v/t.L := by
    unfold v
    rw [size,Nat.div_div_eq_div_mul _ 2,Nat.div_div_eq_div_mul,Nat.mul_comm]
  have lim := (Nat.div_lt_iff_lt_mul (positive ht (t::l))).mpr hx
  rw [e] at diff lim
  have bound := (Nat.div_lt_iff_lt_mul pos).mp lim
  have sep : v < origin.val*t.L ∨ (origin.val+1)*t.L ≤ v := by
    rcases lt_or_gt_of_ne diff with a|a
    · exact .inl ((Nat.div_lt_iff_lt_mul pos).mp a)
    · exact .inr (Nat.le_of_not_gt fun q => by have := (Nat.div_lt_iff_lt_mul pos).mpr q; omega)
  have eq : x = (2*v+t.bit.val)*size tail l + x%size tail l := by
    rw [←hb,show 2*v+x/size tail l%2 = x/size tail l from Nat.div_add_mod _ _,Nat.mul_comm,Nat.div_add_mod]
  exact eq.symm ▸ enterFirst tail origin t l bound sep hp hz
#print axioms readBack
#print axioms enterOther
end
end Short2755.Primary.Trio.Joint
