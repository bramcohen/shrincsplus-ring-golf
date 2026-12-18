import RootPrefixCov
import PrefixRecord
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset CountCert
open Grid.Join.CoverageSplit
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {D J : Type} [DecidableEq J] (read : D → J × Choice) (j : J)

def stores (v : Site) (xs : List Choice) := xs.length ≤ 28 →
   v.1.val = xs.length ∧ ∀ y ∈ xs, y ∈ Set.range v.2

theorem collectedSite (ds : List D) (c : J → ℕ) (H : Body c)
    (xs : List Choice) (t : tracks (H j) xs) :
    stores (collect read ds c H j) (gather read j ds xs) := by
  induction ds generalizing c H xs with
  | nil =>
    intro lim
    simp only [collect,record,gather] at lim ⊢
    have small := t.1.le.trans lim
    exact ⟨by simp [FitsCert.code,t.1,lim],t.2 small⟩
  | cons d ds ih =>
    rw [collect,gather]
    exact ih _ _ _ (insertTrack c H j (read d).1 (read d).2 xs t)

theorem observed (ds : List D) :
    stores (collect read ds (fun _ => 0) default j) (gather read j ds []) :=
  collectedSite read j ds _ _ _ ⟨rfl,by simp⟩

theorem siteCover (k : Fin 3) (v : Site) (xs : List Choice) (s : stores v xs)
    (p : ℚ) (nn : 0 ≤ p) (hp : p ≤ Distinct.rate Zm k) :
    scale*p*PrefixMean.full k xs ≤ value k v + scale*p*HighTail.excess k xs := by
  have sp := scale_pos
  by_cases small : xs.length ≤ 28
  · rw [HighTail.excess,if_pos small,mul_zero,add_zero]
    by_cases e : xs = []
    · rw [e,PrefixMean.empty,mul_zero]
      exact valueNN k v
    have pos := List.length_pos_iff.mpr e
    rw [FitsCert.value,if_pos (show 0 < v.1.val by rw [(s small).1]; exact pos)]
    unfold PrefixMean.full RootPrice.amount
    rw [←umean_mul_left]
    apply umean_mono
    intro t
    split
    next h =>
      have h' := PrefixMean.survives
        (show {y | y ∈ xs} ⊆ Set.range v.2 from fun _ hy => (s small).2 _ hy) h
      rw [RootPrice.score,if_pos h',mul_one]
      exact mul_le_mul_of_nonneg_left hp sp.le
    rw [mul_zero]
    exact RootPrice.nn _ _ _
  rw [HighTail.excess,if_neg small]
  exact le_add_of_nonneg_left (valueNN k v)
#print axioms observed
#print axioms siteCover
end
end Short2755.Primary.RootGame.Counter92
