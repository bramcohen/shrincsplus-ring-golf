import Uniform2754HighSourceOrbitFirstMarkov
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def longEvent (j : ℕ) : Occurrence := fun k n a r =>
  ∃ x : Site, Many.roots ⟨x,(firstFrame k r j).reverse⟩ (Event.tapes k a) (j+12) (46-(j+12)) 64

def longBranch (j : ℕ) : Occurrence := retain (partialAt j 11) (longEvent j)
def shortBranch (j : ℕ) : Occurrence := discard (partialAt j 11) (longEvent j)

theorem partitionGap (k : Fin 3) (n j : ℕ) :
    occurrenceCost (partialAt j 11) k n =
      occurrenceCost (shortBranch j) k n + occurrenceCost (longBranch j) k n := by
  unfold occurrenceCost
  rw [←avgPlus]
  apply congrArg avg
  funext b
  rw [←mul_add,←avgPlus]
  apply congrArg (fun y => Load.unitCap k * avg y)
  funext y
  by_cases g : longEvent j k n b y <;> simp [Masks.ind,longBranch,shortBranch,discard,retain,g]

theorem tailEstimate (k : Fin 3) {j : ℕ} (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) :
    occurrenceCost (longBranch j) k n ≤ Load.unitCap k * (2049*longRate n (j+12)) := by
  let B (r : Ticket) (x : Site) (a : Bucket n) :=
    Many.roots ⟨x,(firstFrame k r j).reverse⟩ (Event.tapes k a) (j+12) (46-(j+12)) 64
  have h := casesCost k n (longBranch j) (fun _ => univ) B (fun _ _ => longRate n (j+12))
    (by
      intro r a m
      obtain ⟨x,e⟩ := m.2
      exact ⟨x,mem_univ _,e⟩)
    (fun r x _ => longRateBound k ⟨x,(firstFrame k r j).reverse⟩ lo hi (by omega) (by omega))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,avgConst] using h

def tailCheck (q k d : ℕ) (a : Fin 3) :=
  commonPrice a q * (Load.unitCap a * (2049 * (((11:ℚ)/4)^q / tilt^d))) ≤ (k:ℚ)/2^20

theorem oneCharge {j d v : ℕ} (a : Fin 3) (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26)
    (low : d ≤ minArea n (j+12)) (check : tailCheck n v d a) :
    commonPrice a n * occurrenceCost (longBranch j) a n ≤ (v:ℚ)/2^20 := by
  refine le_trans ?_ check
  apply mul_le_mul_of_nonneg_left _ (by unfold commonPrice Load.common; positivity)
  refine le_trans (tailEstimate a lo hi early) (mul_le_mul_of_nonneg_left ?_ (Load.capPos a))
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℚ) ≤ 2049)
  exact div_le_div_of_nonneg_left (by positivity)
    (lt_of_lt_of_le zero_lt_one (one_le_pow₀ tiltLo)) (pow_le_pow_right₀ tiltLo low)
#print axioms oneCharge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
