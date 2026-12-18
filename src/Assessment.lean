import Relaxed
import Padded
namespace Short2755.Assessment
open Coverage Windows Joint Relaxed
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000
-- These rounded totals are proposed ceilings. Transfer from the ring is open.
def ceiling (stress : Bool) (w : Row) : Inputs :=
  match stress,w.cap with
  | true,1024 => limits 297541682148 5660297532 2725255584 100000000 7520131068 2056075556
  | true,611382492 => limits 297567960672 5686576056 2753338446 100000000 7561572243 2064812371
  | true,2056437386 => limits 297630525961 5749141345 2820777703 100000000 7660390265 2085607428
  | true,5333738689 => limits 297774810424 5893425808 2979401936 100000000 7889090398 2133532353
  | true,12148001999 => limits 307562713202 6204313550 3335838379 100000000 8385633719 2236654810
  | true,23265933138 => limits 329698710601 6744586196 4002582830 100000000 9260307631 2415454529
  | true,39128479546 => limits 363862222394 7591657426 5167522078 118000000 10659885327 2694907717
  | true,55336026449 => limits 402149966258 8558579558 6672925076 194000000 12296346223 3012860357
  | true,71761947897 => limits 444745774390 9654235379 8600523895 346000000 14196467461 3372126976
  | false,1024 => limits 313311422369 6252761779 2725255584 100000000 9034201500 2472442487
  | false,611382492 => limits 314526711092 6281823647 2753338446 100000000 9083720089 2483041565
  | false,2056437386 => limits 317416584997 6351014554 2820777703 100000000 9201786161 2508267987
  | false,5333738689 => limits 324062296790 6510572629 2979401936 100000000 9474964394 2566399475
  | false,12148001999 => limits 338295911329 6854341588 3335838379 100000000 10067752845 2691454516
  | false,23265933138 => limits 362770305228 7451662858 4002582830 100000000 11110928700 2908184354
  | false,39128479546 => limits 400540256206 8387938417 5167522078 118000000 12777551825 3246663512
  | false,55336026449 => limits 442864880452 9456330945 6672925076 194000000 14722565994 3631385843
  | false,71761947897 => limits 489944295860 10666517843 8600523895 346000000 16976436349 4065599790
  | _,_ => limits 0 0 0 0 0 0
def schedule (stress : Bool) := if stress then tightTable else relaxedTable
def reserve (stress : Bool) : ℚ := if stress then 2544/10^7 else 76031/10^9
theorem capOK (stress : Bool) (w : Row) (hw : w ∈ schedule stress) :
    OK (ceiling stress w) (budget w - reserve stress) := by
  cases stress <;>
    simp [schedule,relaxedTable,tightTable] at hw <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold OK <;> decide +kernel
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

theorem fitCeiling (w : Row) (t : Inputs) (ht : OK t (budget w))
    (r : Raw) (l : ℚ) (hf : Fits (r.norm l) t)
    (hp : acc*r.path D*2^127 ≤ acc*r.heavyM*2^127+l) :
    let rp := pad r t
    r.muLo ≤ rp.muLo ∧ acc*rp.muLo < c ∧ rp.heavyM ≤ rp.muLo ∧ 0 < D ∧
    0 ≤ rp.shift D ∧ 2*rp.shift D+acc*rp.heavyM ≤ 4*D ∧
    rp.Bs D+rp.fire ≤ c+w.excess := by
  intro rp
  have ha : 0 < acc := by decide +kernel
  have hd : 0 < d := by decide +kernel
  have he : (rp.norm l).m = t.m := by
    simp only [rp,pad,Raw.norm]
    field_simp
  obtain ⟨hz,hx,hm,hh,hu,hf,hv,hl⟩ := hf
  have hle : r.muLo ≤ rp.muLo := by
    rw [← he] at hm
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hm (by positivity)) ha
  have fit : Fits (rp.norm l) t :=
    ⟨hz,(hx.trans hm).trans he.ge,he.le,hh,hu,hf,hv,hl⟩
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
theorem fitBand (stress : Bool) (w : Row) (hw : w ∈ schedule stress)
    (r : Raw) (l : ℚ) (hf : Fits (r.norm l) (ceiling stress w))
    (hp : acc*r.path D*2^127 ≤ acc*r.heavyM*2^127+l) :
    let rp := pad r (ceiling stress w)
    r.muLo ≤ rp.muLo ∧ acc*rp.muLo < c ∧ rp.heavyM ≤ rp.muLo ∧ 0 < D ∧
    0 ≤ rp.shift D ∧ 2*rp.shift D+acc*rp.heavyM ≤ 4*D ∧
    rp.Bs D+rp.fire ≤ c+w.excess := by
  have ht : OK (ceiling stress w) (budget w) := by
    obtain ⟨a,b,e,f,g,h⟩ := capOK stress w hw
    refine ⟨a,b,e,f,g,h.trans ?_⟩
    apply sub_le_self
    cases stress <;> unfold reserve <;> norm_num
  exact fitCeiling w _ ht r l hf hp
#print axioms fitBand
end Short2755.Assessment
