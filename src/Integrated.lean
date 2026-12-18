import Clip
namespace Short2755.Primary.Pooled
open Windows Coverage
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 100000

-- A local is a position with weight r, a helper-list probability p,
-- and total coverage x at this list. All targets have already been averaged.
def localAtom (r p x : ℚ) (hr : 0 < r) (hp : 0 ≤ p) (hx : 0 ≤ x) : Atom :=
  ⟨p,acc*2^127*r*x,hp,by
    have ha : 0 < acc := by decide +kernel
    positivity⟩

-- The clipping is to be applied at X=coverage before averaging over helpers.
theorem localSplit (r p x : ℚ) (hr : 0 < r) (hp : 0 ≤ p) (hx : 0 ≤ x) :
    let a := localAtom r p x hr hp hx
    ∃ L H : ℚ, 0 ≤ L ∧ 0 ≤ H ∧ L+H=x ∧
      acc*2^127*r*H = heavy a.x ∧
      (acc*2^127)^2*r^2*L^2 = clip a.x ^ 2 := by
  intro a
  have ha : 0 < acc := by decide +kernel
  obtain ⟨hc,hh,he,_⟩ := split a.x a.hx
  refine ⟨clip a.x/(acc*2^127*r),heavy a.x/(acc*2^127*r),by positivity,by positivity,?_,?_,?_⟩
  · rw [← add_div,he]
    change acc*2^127*r*x/(acc*2^127*r) = x
    field_simp
  · field_simp
  · field_simp

-- Off carries the full diagonal second moment here. Path carries only
-- the heavy mean, so no part of the diagonal is paid twice.
def raw (w : Row) (xs : List Atom) : Raw :=
  ⟨(t w).m/(acc*2^127), E xs heavy/(acc*2^127), (t w).u/(acc*2^127),
    (t w).f/2^127, E xs (fun x => clip x ^ 2)/(acc*2^127)^2,
    fun _ => E xs heavy/(acc*2^127)⟩

theorem delta_eq (w : Row) (xs : List Atom) :
    delta (raw w xs) .single = (shift0 w-E xs heavy)/2^127 := by
  have ha : 0 < acc := by decide +kernel
  unfold delta shift0 raw base D
  dsimp
  field_simp
  ring

theorem total_eq (w : Row) (xs : List Atom) :
    total (raw w xs) .single = Alt131.c + price w xs/2^127 := by
  have ha : 0 < acc := by decide +kernel
  have hd := (repricing .single).1
  obtain ⟨_,_,_,he,_⟩ := pooled xs
  unfold total price
  rw [delta_eq,he]
  unfold raw D
  dsimp
  rw [show (372/100:ℚ) = 4*d .single by decide +kernel]
  field_simp
  ring

def Ready (w : Row) (xs : List Atom) : Prop :=
  let r := raw w xs
  E xs id ≤ acc*r.muLo*2^127 ∧ acc*r.muLo < Alt131.c ∧
  r.heavyM ≤ r.muLo ∧ 0 < D .single ∧
  0 ≤ delta r .single ∧ 2*delta r .single+acc*r.heavyM ≤ 4*D .single ∧
  total r .single ≤ Alt131.c+cost (t w) .single/2^127

theorem ready {w : Row} (hw : w ∈ tightTable) {xs : List Atom}
    (hm : E xs id ≤ (t w).m) (hp : E xs psi ≤ cap w) : Ready w xs := by
  have ha : 0 < acc := by decide +kernel
  have hd := (repricing .single).1
  obtain ⟨_,hh,hs,hj,hb⟩ := priceOK hw xs hm hp
  obtain ⟨_,ht,_⟩ := checkedCaps w hw
  have hm' : acc*(raw w xs).muLo*2^127 = (t w).m := by
    simp only [raw]
    field_simp
  refine ⟨hm.trans hm'.ge,?_,?_,by unfold D; positivity,?_,?_,?_⟩
  · exact lt_of_mul_lt_mul_right (hm'.trans_lt ht) (by positivity)
  · exact div_le_div_of_nonneg_right hh (by positivity)
  · rw [delta_eq]
    positivity
  · have e : acc*(raw w xs).heavyM = E xs heavy/2^127 := by
      simp only [raw]
      field_simp
    rw [delta_eq,e]
    unfold D
    linarith only [hj]
  · rw [total_eq]
    exact add_le_add_right (div_le_div_of_nonneg_right hb (by positivity)) _

-- The actual rate reduction must apply to these capped variables and
-- the complete diagonal; no off-diagonal transfer is assumed separately.
theorem pooledBound (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (atoms : Row → List Atom)
    (mean : ∀ w ∈ tightTable, E (atoms w) id ≤ (t w).m)
    (body : ∀ w ∈ tightTable, E (atoms w) psi ≤ cap w)
    (rates : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      Ready w (atoms w) → ∀ data, momentsOK data w →
      ∃ a e : ℚ, p ≤ allowance * combined131 q a e ∧
        a ≤ tier*(q*tape131 .single w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * ((999818/10^6)/2^127) := by
  obtain ⟨w,hw,hl,hh⟩ := tightCovered q low high
  obtain ⟨data,hd⟩ := moments131 w hw
  obtain ⟨a,e,h,ht,he⟩ := rates w hw hl hh (ready hw (mean w hw) (body w hw)) data hd
  have ok := checked .single w hw
  obtain ⟨_,_,_,_,_,_,_,_,_,hb⟩ := ok
  refine h.trans ?_
  calc
    _ ≤ allowance * (q * bill131 .single w) :=
      mul_le_mul_of_nonneg_left (compose131 (checked .single w hw) hl ht he) (by unfold allowance; positivity)
    _ = q * (allowance * bill131 .single w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
#print axioms localSplit
#print axioms pooledBound
end Short2755.Primary.Pooled
