import Uniform2752InteriorFoldHelpers

/-! Two preimages and the short exit exclusion for actual tickets. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Helpers
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem congruent (x y : Nat) (e : x%2049 = y%2049) :
    ∃ a b : Nat, x + 2049*a = y + 2049*b := by
  refine ⟨y/2049,x/2049,?_⟩
  have h := Nat.mod_add_div x 2049
  rw [e] at h
  calc
    _ = (y%2049 + 2049*(x/2049)) + 2049*(y/2049) := by rw [h]
    _ = _ := by rw [Nat.add_right_comm, Nat.mod_add_div]
theorem short_arith (base a b i : Nat) (ha : a < 1024) (hb : b < 1024) (hi : i ≤ 1) :
    (base+a)%2049 ≠ ((base+b)%2049+1024+i)%2049 := by
  rw [Nat.add_assoc _ 1024, Nat.mod_add_mod]
  intro eq
  obtain ⟨u,v,h⟩ := congruent _ _ eq
  have aligned : base + (a + 2049*u) = base + (b + (1024+i) + 2049*v) := by
    simpa only [Nat.add_assoc] using h
  have same := Nat.add_left_cancel aligned
  rcases Nat.lt_or_ge v u with lt|le
  · have small : b+(1024+i) < 2049 :=
      Nat.add_lt_add_of_lt_of_le hb (Nat.add_le_add_left hi 1024)
    have lower := Nat.mul_le_mul_left 2049 lt
    rw [Nat.mul_succ, Nat.add_comm] at lower
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right small (2049*v))
      (Nat.le_trans lower (Nat.le_add_left _ a)))) same.symm
  · have lt : a < b+(1024+i) := Nat.lt_of_lt_of_le ha
      (Nat.le_trans (Nat.le_add_right 1024 i) (Nat.le_add_left _ b))
    exact (Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_left 2049 le))) same
theorem next_site (base a i : Nat) :
    (2*((base+a)%2049)+i)%2049 = (2*base+(2*a+i))%2049 := by
  rw [← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.mul_add, Nat.add_assoc]
theorem child_unique (x y i : Nat) (hx : x < 2049) (hy : y < 2049)
    (eq : (2*x+i)%2049 = (2*y+i)%2049) : x = y := by
  obtain ⟨u,v,h⟩ := congruent _ _ eq
  rw [Nat.add_right_comm _ i,Nat.add_right_comm (2*y) i] at h
  have cancel := Nat.add_right_cancel h
  have same := congrArg (fun t => 1025*t%2049) cancel
  simp only [Nat.mul_add, Nat.mul_left_comm 1025 2049,Nat.add_mul_mod_self_left,
    ← Nat.mul_assoc 1025 2, show 1025*2 = 1+2049 by rfl,Nat.add_mul,Nat.one_mul,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at same
  exact same
theorem other_child (y : Nat) (v : Bool) :
    (2*((y+1024+v.toNat)%2049)+(!v).toNat)%2049 = (2*y+v.toNat)%2049 := by
  rw [Nat.add_assoc y, next_site]
  have h : 2*(1024+v.toNat)+(!v).toNat = v.toNat+2049 := by cases v <;> rfl
  rw [h, ← Nat.add_assoc, Nat.add_mod_right]
theorem arrival_arith (x y : Nat) (hx : x < 2049) (hy : y < 2049) (u v : Bool) :
    (x = (y+1024+v.toNat)%2049 ∧ u = !v) ↔
      (2*x+u.toNat)%2049 = (2*y+v.toNat)%2049 ∧ x ≠ y := by
  constructor
  · rintro ⟨rfl,rfl⟩
    refine ⟨other_child y v,?_⟩
    have h := short_arith y 0 0 v.toNat (by decide) (by decide) (by cases v <;> decide)
    rw [Nat.add_zero,Nat.mod_eq_of_lt hy] at h
    exact Ne.symm h
  · rintro ⟨same,ne⟩
    have diff : u ≠ v := by
      rintro rfl
      exact ne (child_unique _ _ _ hx hy same)
    have opposite : u = !v := by cases u <;> cases v <;> simp_all
    rw [opposite] at same
    exact ⟨child_unique _ _ _ hx (Nat.mod_lt _ (by decide : 0 < 2049))
      (same.trans (other_child y v).symm),opposite⟩

variable {k : Fin 3} {r x : Ticket} {t : ℕ}

theorem moves (k : Fin 3) (x : Ticket) (t : ℕ) :
    site k x (t+1) = (2*site k x t+(Event.turn x t).toNat)%2049 := rfl

theorem arrival_iff : ArrivesAt k r x t ↔
    site k x (t+1) = site k r (t+1) ∧ site k x t ≠ site k r t :=
  arrival_arith _ _ ((Event.path k x).site t).isLt ((Event.path k r).site t).isLt
    (Event.turn x t) (Event.turn r t)

theorem appendBit {d x : Nat} (h : x < 2^d) (b : Bool) :
    2*x+b.toNat < 2^(d+1) := by
  rw [Nat.pow_succ,Nat.mul_comm _ 2]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by cases b <;> decide : b.toNat < 2) (2*x))
    (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h))

theorem translated (start : site k x t = site k r t) (d : ℕ) :
    ∃ b i j : ℕ, i < 2^d ∧ j < 2^d ∧
      site k x (t+d) = (b+i)%2049 ∧ site k r (t+d) = (b+j)%2049 := by
  induction d with
  | zero =>
    refine ⟨site k r t,0,0,by decide,by decide,?_⟩
    simp only [Nat.add_zero,Nat.mod_eq_of_lt
      (show site k r t < 2049 from ((Event.path k r).site t).isLt)]
    exact ⟨start,True.intro⟩
  | succ d ih =>
    obtain ⟨b,i,j,hi,hj,hx,hr⟩ := ih
    refine ⟨2*b,2*i+(Event.turn x (t+d)).toNat,2*j+(Event.turn r (t+d)).toNat,
      ?_,?_,?_,?_⟩
    · exact appendBit hi _
    · exact appendBit hj _
    · rw [← Nat.add_assoc,moves,hx,next_site]
    · rw [← Nat.add_assoc,moves,hr,next_site]

theorem noArrival (start : site k x t = site k r t) {s : ℕ}
    (lo : t ≤ s) (hi : s ≤ t+10) : ¬ ArrivesAt k r x s := by
  obtain ⟨b,i,j,hi',hj,hx,hr⟩ := translated start (s-t)
  rw [Nat.add_sub_of_le lo] at hx hr
  have cap : 2^(s-t) ≤ (1024 : ℕ) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact hi))
  intro arrive
  have eq := arrive.1
  unfold arrivalSite at eq
  rw [hx,hr] at eq
  exact short_arith b i j (Event.turn r s).toNat (Nat.lt_of_lt_of_le hi' cap) (Nat.lt_of_lt_of_le hj cap)
    (by cases Event.turn r s <;> decide) eq

#print axioms congruent
#print axioms short_arith
#print axioms next_site
#print axioms child_unique
#print axioms other_child
#print axioms arrival_arith
#print axioms moves
#print axioms arrival_iff
#print axioms appendBit
#print axioms translated
#print axioms noArrival
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
