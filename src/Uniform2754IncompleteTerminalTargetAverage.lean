import Uniform2754IncompleteTerminalPointwise
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
variable {R : Roots} {a B : ℕ} {S U : Finset (Fin n)} {rho : ℕ → ℚ≥0}

def mean3 (S : Finset (Fin n)) (F : MaskRow S → MaskRow S → EndRow S → ℚ) :=
  maskMean (fun m => maskMean (fun l => avg (F m l)))

theorem mean3Series {X : Type} (T : Finset X) (k : ℚ)
    (F : X → MaskRow S → MaskRow S → EndRow S → ℚ) :
    mean3 S (fun m l z => ∑ x ∈ T, k * F x m l z) =
      ∑ x ∈ T, k * mean3 S (F x) := by
  have inner (m : MaskRow S) :
      maskMean (fun l => avg (fun z => ∑ x ∈ T, k * F x m l z)) =
        ∑ x ∈ T, k * maskMean (fun l => avg (F x m l)) := by
    simp only [avgOver,avgTimes]
    rw [maskSeries T (fun x l => k * avg (F x m l))]
    simp only [maskLeft]
  rw [mean3,funext inner,maskSeries T (fun x m => k * maskMean (fun l => avg (F x m l)))]
  simp only [maskLeft,mean3]

theorem prefixMass (l : ℕ) :
    ∑ _ ∈ words l, (1 / 2^l : ℚ) ≤ 1 := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (wordsSum l)
  intro x hx
  obtain ⟨f,_,rfl⟩ := mem_image.mp hx
  rw [List.length_ofFn]

theorem targetAverage (ok : Rates R) (ha : a ≤ 8) (cost : Enough rho)
    (branch : B = 36 ∨ B = 40) (small : n ≤ 28)
    (hr : U.Nonempty → 2 ≤ U.card ∧ U.card ≤ 28) (k : Fin 3) (sub : U ⊆ S) :
    let p := rates R a U.card 0
    averageValue p k B U S ≤ tailBill (endAtCut B rho p) ∅ S U := by
  intro p
  obtain ⟨A,h⟩ := finiteCover p k S U branch small
  let F := byPrefix p B S U A
  let L := tailBill (endAtCut B rho p) ∅ S U
  have le (bs : List Bool) : mean3 S (F bs) ≤ L :=
    averageSum ok ha cost branch small hr (A bs) (h.valid bs) (F bs) (fun _ _ _ => le_rfl)
  have upper : averageValue p k B U S ≤
      mean3 S (fun m l z => ∑ bs ∈ words (44-B), (1 / 2^(44-B) : ℚ) * F bs m l z) :=
    maskMono fun m => maskMono fun l => avgMono (h.pointwise (by omega) sub m l)
  rw [mean3Series] at upper
  refine upper.trans ((sum_le_sum fun bs _ =>
    mul_le_mul_of_nonneg_left (le bs) (by positivity)).trans ?_)
  rw [←sum_mul]
  exact mul_le_of_le_one_left (tailNN ..) (prefixMass _)

#print axioms targetAverage
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
