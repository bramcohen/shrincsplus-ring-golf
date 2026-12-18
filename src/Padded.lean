import Joint
namespace Short2755.Joint
open Coverage Windows
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

private theorem filled (x t : Inputs) (b : ℚ) (hf : Fits x t)
    (he : x.m = t.m) (ht : OK t b) :
    x.m < C ∧ x.h ≤ x.m ∧ 0 ≤ shift x d ∧ 2*shift x d+x.h ≤ 4*d ∧ fixedCharge x ≤ b := by
  obtain ⟨hz,hx,_,hh,hu,hf,hv,hl⟩ := hf
  obtain ⟨_,_,hm,hs,_,hb⟩ := ht
  have hd : 0 < d := by decide +kernel
  have hm' := he.trans_lt hm
  refine ⟨hm',hx,?_,?_,le_trans ?_ hb⟩
  · unfold shift at *
    linarith only [he,hh,hs]
  · unfold shift
    linarith only [hm',hz,hd]
  have hs' : shift x d ^ 2 - shift t d ^ 2 ≤ (t.h-x.h)*(4*d) := by
    have hp : 0 ≤ 4*d-shift x d-shift t d := by
      unfold shift
      linarith only [hm',hm,hz,hh,hd]
    have eq : shift x d-shift t d = t.h-x.h := by unfold shift; rw [he]; ring
    have h := mul_nonneg (sub_nonneg.mpr hh) hp
    rw [← eq] at h ⊢
    linarith only [h]
  unfold fixedCharge
  rw [he]
  apply add_le_add _ hf
  apply add_le_add _ hu
  apply add_le_add _ hl
  field_simp
  linarith only [hs',hv]

def pad (r : Raw) (t : Inputs) : Raw := { r with muLo := t.m/(acc*2^127) }

theorem padded (half : Bool) (w : Row) (hw : w ∈ tightTable)
    (r : Raw) (l : ℚ) (hf : Fits (r.norm l) (target half w))
    (hp : acc*r.path D*2^127 ≤ acc*r.heavyM*2^127+l) :
    let rp := pad r (target half w)
    r.muLo ≤ rp.muLo ∧ acc*rp.muLo < c ∧ rp.heavyM ≤ rp.muLo ∧ 0 < D ∧
    0 ≤ rp.shift D ∧ 2*rp.shift D+acc*rp.heavyM ≤ 4*D ∧
    rp.Bs D+rp.fire ≤ c+w.excess := by
  intro rp
  have ha : 0 < acc := by decide +kernel
  have hd : 0 < d := by decide +kernel
  have he : (rp.norm l).m = (target half w).m := by
    simp only [rp,pad,Raw.norm]
    field_simp
  obtain ⟨hz,hx,hm,hh,hu,hf,hv,hl⟩ := hf
  have hle : r.muLo ≤ rp.muLo := by
    rw [← he] at hm
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hm (by positivity)) ha
  have fit : Fits (rp.norm l) (target half w) :=
    ⟨hz,(hx.trans hm).trans he.ge,he.le,hh,hu,hf,hv,hl⟩
  have ht : OK (target half w) (budget w) := by
    obtain ⟨a,b,e,f,g,h⟩ := checked half w hw
    refine ⟨a,b,e,f,g,h.trans ?_⟩
    unfold allowance
    apply sub_le_self
    split <;> norm_num
  obtain ⟨hm',hh',hs,hj,hb⟩ := filled _ _ _ fit he ht
  simp only [Raw.norm,fixedCharge,shift,C,budget] at hm' hh' hs hj hb
  refine ⟨hle,?_,?_,by unfold D; positivity,?_,?_,?_⟩
  · exact lt_of_mul_lt_mul_right hm' (by positivity)
  · exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hh' (by positivity)) ha
  · unfold Raw.shift D; linarith only [hs]
  · unfold Raw.shift D; linarith only [hj]
  · change acc*rp.path D*2^127 ≤ acc*rp.heavyM*2^127+l at hp
    unfold Raw.Bs Raw.shift D
    unfold D at hp
    field_simp at hb ⊢
    linarith only [hb,mul_le_mul_of_nonneg_right hp hd.le]
#print axioms padded
end Short2755.Joint
