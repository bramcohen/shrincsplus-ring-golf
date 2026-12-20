import Uniform2754HighSourceOrderedEventOrdWordSlice
import Uniform2754HighSourceOrderedEventOrdWordMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable (w : ℕ → Bool) (path : ℕ → Site)
  (hp : ∀ s, path (s+1) = step (path s) (w s))
  (p : Forest.FPar) (rateOK : RatesOK p.q (rowR p.u p.z) (Frow (ForestMass.weight p)))
  {u : Data} (hrate : Rates u p) (ok : Valid u) (hkRate : ∀ t, u.kap t = price t)
  (orient : w 9 = true) (ready : Date.WordRecur.Tables)

include hp hrate ok hkRate orient ready

theorem base_step (i : Fin 31) : (base w path p rateOK).Step (i.val+10) := by
  have he : (fun c => env w i (c - cc (path (i.val+11)))) =
      Date.WordRecur.envelope i (.word (w (i.val+10)) (w (i.val+11)))
        (2*center w path (i.val+10)-2) (center w path (i.val+11)) :=
    funext (envelope_shift w path hp i)
  have ha := absolute_background w p path hp hrate ok hkRate orient i
  rw [he] at ha
  have hlo : 1 ≤ i.val+10 := by omega
  have hi : i.val+10 ≤ 45 := by omega
  have hs := sliceStep_K0_word ready i (w (i.val+10)) (w (i.val+11))
    (center w path (i.val+10)) (center w path (i.val+11)) ha
    (root_image w path hlo hi) (alignment w path hp hlo)
  have hu : (6:ℝ) * (1438/100000) = (↑(8628/100000:ℚ):ℝ) := by norm_num
  have h1 : ForestMoment.basePrice (i.val+10) = (kapF i.castSucc:ℝ) :=
    ForestMoment.basePrice_eq i.castSucc
  have h2 : ForestMoment.basePrice (i.val+11) = (kapF i.succ:ℝ) :=
    ForestMoment.basePrice_eq i.succ
  simp only [Schedule.Step,base,show i.val+10+1 = i.val+11 by omega,h1,h2,hu]
  exact hs

theorem main : ForestMoment.Main (base w path p rateOK) where
  run := rfl
  hit := rfl
  price := ForestMoment.basePrice_eq
  steps := by
    intro s lo hi
    obtain ⟨i,rfl⟩ : ∃ i : Fin 31, s = i.val+10 := ⟨⟨s-10,by omega⟩,by simp; omega⟩
    exact base_step w path hp p rateOK hrate ok hkRate orient ready i

theorem middle_bound (roots : ℕ → Slice) (N : ℕ) :
    ∑ Q ∈ middle roots N 36,
      (ForestMoment.extend (base w path p rateOK)).mass (readDay Q) 36 9 ∅ ≤ 37173/1000000 :=
  mass w path hp p rateOK hrate ok hkRate
    (main w path hp p rateOK hrate ok hkRate orient ready) roots N

#print axioms middle_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
