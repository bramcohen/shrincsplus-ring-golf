import Uniform2754LateProductRunRaw
import Uniform2754LateProductStep
import Uniform2754LateProductPeak

namespace Uniform2754.LateProduct
open Digits
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def scaled (f : NatTable) : Table := fun e l => (f e l : ℚ)/2^212

def Covers (p : Linear) (s : Slot) :=
  s.ratio ≤ (p.a:ℚ)/2^224 ∧ s.ratio*s.early ≤ (p.e:ℚ)/2^224 ∧
    s.ratio*s.late ≤ (p.l:ℚ)/2^224

def Choices (p : Digits.Options) (q : Linear) :=
  q = p.fresh ∨ q = p.x ∨ q = p.y ∨ q = p.z

structure Adequate (p : Rates) (r : Ratios) (u b : ℕ) : Prop where
  fits : p.plain.fits
  plain : ∀ s, ordinary r u b s → ∃ q, Choices p.plain q ∧ Covers q s
  y : ∀ t, Covers p.y (marked 2 t r.y r.py)
  z : ∀ t, Covers p.z (marked 3 t r.z r.pz)

theorem single_le {p : Linear} {s : Slot} (h : Covers p s) (f : NatTable) (e l : ℕ) :
    s.step (scaled f) e l ≤ scaled (single p f) e l := by
  let v := f e l
  let E := f (e+1) l
  let L := f e (l+1)
  have ceil : (p.apply v E L : ℚ) ≤ (single p f e l : ℚ) * 2^224 := by
    have hn := ceiling_ge (p.apply v E L) Digits.unit (by decide)
    change (p.apply v E L : ℚ) ≤ ((ceilRatio (p.apply v E L) Digits.unit : ℕ):ℚ) *
      (2:ℚ)^224
    exact_mod_cast hn
  have le := (div_le_iff₀ (show (0:ℚ)<2^224 by positivity)).mpr ceil
  unfold Slot.step scaled
  rw [mul_add,mul_add,←mul_assoc s.ratio s.early,←mul_assoc s.ratio s.late]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h.1 (by positivity))
    (mul_le_mul_of_nonneg_right h.2.1 (by positivity)))
    (mul_le_mul_of_nonneg_right h.2.2 (by positivity))).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right le (by positivity : (0:ℚ) ≤ 2^212))
  simp only [Linear.apply,Nat.cast_add,Nat.cast_mul,v,E,L]
  exact le_of_eq (by ring)

theorem score_le {p : Digits.Options} {q : Linear} (h : Choices p q) (v e l : ℕ) :
    q.apply v e l ≤ score p v e l := by
  unfold score
  rcases h with rfl | rfl | rfl | rfl
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

def tables (p : Rates) (d x j : ℕ) := readCell (d+1) (iter p.plain (d+1) x j)

theorem rows_of_check {p : Rates} {d x u b : ℕ} {r : Ratios} {f : Table}
    (hp : Adequate p r u b) (hc : checkFields p.plain d x = true)
    (hi : Under d f (scaled (readCell (d+1) x))) :
    Rows (ordinary r u b) d f (fun t => scaled (tables p d x t)) := by
  refine ⟨hi,?_⟩
  intro j hj s hs e l hel
  obtain ⟨q,hq,hcov⟩ := hp.plain s hs
  refine (single_le hcov (tables p d x j) e l).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have bound : e+(d+1)*l < (d+1)*(d+1) := by
    have h := Nat.mul_le_mul_left (d+1) (show l ≤ d by omega)
    rw [Nat.mul_succ]
    omega
  have ok : Small (iter p.plain (d+1) x j) := by
    have g := List.all_eq_true.mp hc j (List.mem_range.mpr hj)
    have h : fields ((d+1)*(d+1)) (iter p.plain (d+1) x j) =
        iter p.plain (d+1) x j := eq_of_beq g
    exact h ▸ fields_small ((d+1)*(d+1)) (iter p.plain (d+1) x j)
  unfold tables single readCell
  rw [iter.eq_2,read_next hp.fits ok bound,
    show e+1+(d+1)*l = e+(d+1)*l+1 by omega,Nat.mul_succ (d+1) l,← Nat.add_assoc e]
  exact Nat.div_le_div_right (Nat.add_le_add_right (score_le hq _ _ _) _)

theorem ends_of_check {p : Rates} {d x u b : ℕ} {r : Ratios}
    (hr : r.safe) (hp : Adequate p r u b) :
    Ends (specials r) d (fun t => scaled (tables p d x t)) ((maxPrice p d x : ℚ)/2^212) := by
  intro ys hy len
  obtain ⟨y,z,rfl⟩ := hy
  unfold extra at len ⊢
  have le (v : ℕ) (h : v ≤ maxPrice p d x) :
      (v:ℚ)/2^212 ≤ (maxPrice p d x:ℚ)/2^212 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  have one (hd : 1 ≤ d) :
      max (single p.y (tables p d x (d-1)) 0 0) (single p.z (tables p d x (d-1)) 0 0)
        ≤ maxPrice p d x := by
    unfold maxPrice
    dsimp only
    rw [if_pos hd]
    exact le_max_of_le_right (le_max_left _ _)
  by_cases hz : z=0 <;> by_cases hy : y=0 <;>
    simp only [hz,hy,if_true,if_false,List.nil_append,List.cons_append,List.length_nil,
      List.length_cons,Nat.sub_zero,run] at len ⊢
  · exact le _ (le_max_left _ _)
  · exact (single_le (hp.y y) _ 0 0).trans (le _ ((le_max_left _ _).trans (one len)))
  · exact (single_le (hp.z z) _ 0 0).trans (le _ ((le_max_right _ _).trans (one len)))
  · have sy := marked_safe hr.2.1 hr.2.2.2.1 2 y
    have sub : Under 1 ((marked 3 z r.z r.pz).step (scaled (tables p d x (d-2))))
        (scaled (single p.z (tables p d x (d-2)))) :=
      fun e l _ => single_le (hp.z z) _ e l
    refine (sub.step sy 0 0 le_rfl).trans ((single_le (hp.y y) _ 0 0).trans (le _ ?_))
    unfold maxPrice
    dsimp only
    rw [if_pos (show 2 ≤ d from len)]
    exact le_max_of_le_right (le_max_right _ _)

theorem certify {p : Rates} {d x u b price : ℕ} {r : Ratios} {f : Table}
    (hr : r.safe) (hp : Adequate p r u b)
    (start : Under d f (scaled (readCell (d+1) x))) (ok : withSlots p d x = some price) :
    Certified d u b r f ((price : ℚ)/2^212) := by
  unfold withSlots at ok
  split at ok
  · cases ok
    exact ⟨_,rows_of_check hp (by assumption) start,ends_of_check hr hp⟩
  contradiction

#print axioms certify
end Uniform2754.LateProduct
