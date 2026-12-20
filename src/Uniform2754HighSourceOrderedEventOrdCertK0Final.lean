import Uniform2754HighSourceOrderedEventOrdCertK0Cases
import Uniform2754HighSourceOrderedEventOrdDenseSlice

/-!
Close the K = 0 cases. The dense certificate also applies to every credited
slice, including a touching pair with an occupied midpoint. Only isolated
root kids need the sparse certificates. The empty slice is handled by
K0Cases.step after the nonempty certificates have been assembled.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace K0Final
open K0Cases

variable {rootKid : Finset Site} {As : Finset Coord} {c1 c2 c3 c4 : Coord}

theorem complete (g : Geometry rootKid As c1 c2 c3 c4) (P : Finset Site → List ℕ → Prop)
    (cover : ∀ S l, runsOf S = some l → S.Nonempty → ¬ IsFull S →
      (2049 ≤ 7 * (kids S ∪ rootKid).card ∨ Meet S As) → Dense.Shape S rootKid As c1 c2 c3 c4 → P S l)
    (first : ∀ S l, runsOf S = some l → Stage1 rootKid S → P S l)
    (quiet : ∀ S l, runsOf S = some l → Stage2 rootKid S c1 c2 c3 c4 → P S l)
    (heavy : ∀ S l, runsOf S = some l → HeavyWindow.Core rootKid S → HeavyWindow.Witness rootKid S → P S l) :
    ∀ S l, runsOf S = some l → S.Nonempty → P S l := by
  have applyCover (S : Finset Site) (l : List ℕ) (hl : runsOf S = some l) (hne : S.Nonempty)
      (hd : 2049 ≤ 7 * (kids S ∪ rootKid).card ∨ Meet S As) : P S l :=
    cover S l hl hne (fun h => by rw [runsOf_of_full h] at hl; contradiction) hd
      (Dense.shape_of g.r g.shape g.first g.second g.third g.fourth g.isolated)
  exact exhaust g P
    (fun S l hl hne hd => applyCover S l hl hne (Or.inl hd))
    (fun S l hl hne _ hm _ => applyCover S l hl hne (Or.inr hm))
    first quiet
    (fun S l hl hc hm => applyCover S l hl hc.1 (Or.inr hm))
    heavy
    (fun S l hl hc hm => applyCover S l hl hc.1 (Or.inr hm))


theorem hcert_K0_s10 {kapt B : ℝ} {orph : Site → ℝ}
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((4031 / 250000000 : ℚ) : ℝ))
    (hkt : kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((132021973 / 25000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049)
    (g : Geometry rootKid As c1 c2 c3 c4) :
    ∀ S l, runsOf S = some l → S.Nonempty → Row kapK10 actQ As c1 c2 c3 c4 S l :=
  complete g _
    (hcert_dense_s10 g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage1_s10 g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage2_s10 g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage2_heavy_s10As g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)

theorem sliceStep_K0_s10 {kapt B : ℝ} {orph : Site → ℝ}
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((4031 / 250000000 : ℚ) : ℝ))
    (hkt : kapt + ((4031 / 250000000 : ℚ) : ℝ) ≤ ((132021973 / 25000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049)
    (g : Geometry rootKid As c1 c2 c3 c4) :
    SliceStep 6 (kapK10 : ℝ) kapt 6 (↑(8628 / 100000 : ℚ)) B As {c1,c2,c3,c4} orph rootKid curRS nxtRS :=
  K0Cases.step (by unfold kapK10; norm_num) actQ hact hA
    (hcert_K0_s10 actQ hact hA hbg0 hkt As c1 c2 c3 c4 g)

theorem hcert_K0_s16 {kapt B : ℝ} {orph : Site → ℝ}
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((1 / 5000000 : ℚ) : ℝ))
    (hkt : kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((22925147 / 5000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049)
    (g : Geometry rootKid As c1 c2 c3 c4) :
    ∀ S l, runsOf S = some l → S.Nonempty → Row kapK16 actQ As c1 c2 c3 c4 S l :=
  complete g _
    (hcert_dense_s16 g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage1_s16 g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage2_s16 g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)
    (hcert_stage2_heavy_s16As g.card actQ hact hA hbg0 hkt As c1 c2 c3 c4)

theorem sliceStep_K0_s16 {kapt B : ℝ} {orph : Site → ℝ}
    (actQ : Finset Site → ZMod 2049 → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (hbg0 : ∀ x, orph x * B * kapt ≤ ((1 / 5000000 : ℚ) : ℝ))
    (hkt : kapt + ((1 / 5000000 : ℚ) : ℝ) ≤ ((22925147 / 5000000 : ℚ) : ℝ))
    (As : Finset (ZMod 2049)) (c1 c2 c3 c4 : ZMod 2049)
    (g : Geometry rootKid As c1 c2 c3 c4) :
    SliceStep 6 (kapK16 : ℝ) kapt 6 (↑(8628 / 100000 : ℚ)) B As {c1,c2,c3,c4} orph rootKid curRS nxtRS :=
  K0Cases.step (by unfold kapK16; norm_num) actQ hact hA
    (hcert_K0_s16 actQ hact hA hbg0 hkt As c1 c2 c3 c4 g)

#print axioms hcert_K0_s10
#print axioms hcert_K0_s16
#print axioms sliceStep_K0_s10
#print axioms sliceStep_K0_s16

end K0Final
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
