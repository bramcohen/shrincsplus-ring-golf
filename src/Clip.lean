import Close

namespace Short2755.Primary.Pooled
open Windows Coverage
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000

-- x is the entire conditional direct coverage for a fixed helper list,
-- after multiplication by acc * 2^127 * slot / Y. One list is one atom.
def clip (x : ℚ) := min x (186/100)
def heavy (x : ℚ) := x-clip x
def psi (x : ℚ) := heavy x + (clip x)^2/(372/100)
def excess (x : ℚ) := max (x-39/100) 0

theorem split (x : ℚ) (hx : 0 ≤ x) :
    0 ≤ clip x ∧ 0 ≤ heavy x ∧ clip x + heavy x = x ∧ heavy x ≤ psi x := by
  have hc : clip x ≤ x := min_le_left _ _
  exact ⟨le_min hx (by norm_num),sub_nonneg.mpr hc,by unfold heavy; ring,
    le_add_of_nonneg_right (by positivity)⟩

-- The cost of any other pointwise split (light y, heavy x-y) is at least psi.
theorem optimal (x y : ℚ) (hy : y ≤ x) :
    psi x ≤ x-y + y^2/(372/100) := by
  unfold psi heavy clip
  rcases le_total x (186/100 : ℚ) with h|h
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ (372/100 : ℚ)-x-y by linarith)]
  · rw [min_eq_right h]
    nlinarith only [sq_nonneg (y-186/100)]

theorem charge (x : ℚ) (hx : 0 ≤ x) :
    psi x ≤ (39/372)*x + (333/372)*excess x := by
  rcases le_total x (39/100 : ℚ) with h|h
  · have hh : excess x = 0 := max_eq_right (sub_nonpos.mpr h)
    rw [hh]
    apply (optimal x x le_rfl).trans
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr h)]
  · have hh : excess x = x-39/100 := max_eq_left (sub_nonneg.mpr h)
    rw [hh]
    apply (optimal x _ h).trans
    linarith

structure Atom where
  mass : ℚ
  x : ℚ
  hw : 0 ≤ mass
  hx : 0 ≤ x

def E (xs : List Atom) (f : ℚ → ℚ) := (xs.map fun z => z.mass * f z.x).sum

theorem pooled (xs : List Atom) :
    0 ≤ E xs heavy ∧ E xs heavy ≤ E xs id ∧ E xs heavy ≤ E xs psi ∧
    E xs psi = E xs heavy + E xs (fun x => (clip x)^2)/(372/100) ∧
    E xs psi ≤ (39/372)*E xs id + (333/372)*E xs excess := by
  induction xs with
  | nil => norm_num [E]
  | cons a xs ih =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := ih
    obtain ⟨hc,hh,he,hp⟩ := split a.x a.hx
    have hw := a.hw
    simp only [E,List.map_cons,List.sum_cons,id_eq] at *
    refine ⟨add_nonneg (mul_nonneg hw hh) h1,add_le_add ?_ h2,
      add_le_add (mul_le_mul_of_nonneg_left hp hw) h3,?_,?_⟩
    · exact mul_le_mul_of_nonneg_left (by linarith only [hc,he]) hw
    · rw [h4]
      unfold psi
      ring
    · linarith only [h5,mul_le_mul_of_nonneg_left (charge a.x a.hx) hw]

def t (w : Row) := target .single w
def cap (w : Row) := (219/1000)*(t w).m
def shift0 (w : Row) := (t w).m-base+d .single
def price (w : Row) (xs : List Atom) :=
  E xs psi + ((t w).m^2/10^6 + (shift0 w-E xs heavy)^2)/(4*d .single) + (t w).u + (t w).f
def fits (w : Row) : Prop :=
  0 ≤ (t w).m ∧ (t w).m < base ∧ cap w ≤ shift0 w ∧ 2*shift0 w ≤ 4*d .single ∧
  cap w + ((t w).m^2/10^6 + shift0 w ^ 2)/(4*d .single) + (t w).u + (t w).f ≤
    cost (t w) .single

theorem checkedCaps (w : Row) (hw : w ∈ tightTable) : fits w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold fits <;> decide +kernel

theorem ofTail {w : Row} {xs : List Atom}
    (hm : E xs id ≤ (t w).m) (ht : E xs excess ≤ (t w).m/8) :
    E xs psi ≤ cap w := by
  obtain ⟨h1,h2,_,_,h⟩ := pooled xs
  unfold cap
  linarith

theorem priceOK {w : Row} (hw : w ∈ tightTable) (xs : List Atom)
    (hm : E xs id ≤ (t w).m) (hp : E xs psi ≤ cap w) :
    0 ≤ E xs heavy ∧ E xs heavy ≤ (t w).m ∧
    0 ≤ shift0 w - E xs heavy ∧
    2*(shift0 w-E xs heavy)+E xs heavy ≤ 4*d .single ∧
    price w xs ≤ cost (t w) .single := by
  obtain ⟨hz,h1,h2,_,_⟩ := pooled xs
  obtain ⟨_,_,h3,h4,h5⟩ := checkedCaps w hw
  have hn := sub_nonneg.mpr ((h2.trans hp).trans h3)
  refine ⟨hz,h1.trans hm,hn,by linarith only [hz,h4], le_trans ?_ h5⟩
  unfold price
  have hd := (repricing .single).1
  have hs := pow_le_pow_left₀ hn (sub_le_self _ hz) 2
  exact add_le_add_left (add_le_add_left (add_le_add hp
    (div_le_div_of_nonneg_right (add_le_add_right hs _) (by positivity))) _) _

#print axioms priceOK
end Short2755.Primary.Pooled
