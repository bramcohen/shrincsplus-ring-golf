import Uniform2754RimArithmeticScaleFive

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
set_option maxHeartbeats 1200000

theorem linear (g : GuardRank) {A : ℕ} (ha : A ∈ turns) (B m : ℕ) (cut : Cut)
    (L : List GuardRank) :
    (L.map fun q => q.w * five A B m cut 1 (fun k => count g q k m)).sum =
    five A B m cut (L.map GuardRank.w).sum
      (fun k => (L.map fun q => q.w * count g q k m).sum) := by
  induction L with
  | nil => simp [five]
  | cons q L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [turns] at ha
    rcases ha with rfl | rfl <;> simp [five] <;> ring

theorem other_eq (g : GuardRank) {A B : ℕ} (ha : A ∈ turns) (hb : B ∈ turns)
    (cut : Cut) (m : ℕ) (hm : m < 16) :
    avoid g A B (positions cut) m =
      five A B m cut 255 (fun k => digit (side g k) m) := by
  have e (q : GuardRank) := scan_total g q ha hb m cut
  unfold passed at e
  simp only [avoid,e,linear g ha,side_eq g _ m hm,rankSanity.1]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardPack
