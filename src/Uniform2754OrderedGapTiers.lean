import Uniform2754OrderedGapLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest Paired.Forest.Single
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
noncomputable section
set_option maxHeartbeats 2400000

/-- Compare cumulative counts of rates at least 2, at least 8, and at least 4.
An extra rate of 8 can replace a rate of 4. -/
def Tier.Below (s t : Tier) :=
  s.recent ≤ t.recent ∧ s.high ≤ t.high ∧ s.high+s.mid ≤ t.high+t.mid

theorem Tier.Below.rates {s t : Tier} (h : s.Below t) (i : ℕ) :
    Envelope.rates s.high s.mid s.recent i ≤ Envelope.rates t.high t.mid t.recent i := by
  unfold Envelope.rates
  obtain ⟨_,_,_⟩ := h
  split_ifs <;> first | norm_num1; done | omega

private theorem coef_le (n : ℕ) (f g : ℕ → ℚ) (nn : ∀ i, 0 ≤ f i)
    (le : ∀ i, f i ≤ g i) (d : ℕ) : Envelope.coeff n f d ≤ Envelope.coeff n g d := by
  induction n generalizing f g d with
  | zero => cases d <;> simp [Envelope.coeff]
  | succ n ih =>
    cases d with
    | zero => simp [Envelope.coeff]
    | succ d =>
      simp only [Envelope.coeff]
      have sub := ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i => nn _) (fun i => le _)
      exact add_le_add (sub _) (mul_le_mul (mul_le_mul_of_nonneg_left (le 0) (by positivity))
        (sub _) (coeffNN _ _ (fun _ => nn _) _) (mul_nonneg (by positivity) ((nn _).trans (le _))))

theorem Tier.Below.forecast_le {s t : Tier} (h : s.Below t)
    (n : ℕ) (k : Fin 3) (j d : ℕ) : forecast n k j s d ≤ forecast n k j t d := by
  have e : 1 ≤ degreeScale k.val (j+1) := le_max_left ..
  unfold forecast
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (coef_le n _ _ ?_ h.rates _) (by norm_num)) (by positivity)
  intro i
  unfold Envelope.rates
  split_ifs <;> norm_num

def upperTier (n c : ℕ) (w : Paired.Window) (r : ℕ) : Tier :=
  let recent := min n (r+w.x+w.y+(if c<2 then w.z else 0))
  let high := min recent (min 1 r + (if w.tx=0 then 0 else 1) + (if w.ty=0 then 0 else 1))
  ⟨recent,high,min (recent-high) (if c=0 ∧ w.tz≠0 then 1 else 0)⟩

theorem grouping_below {n : ℕ} {w : Paired.Window} {s : Summary} (fit : FitsSummary n w s)
    (c r : ℕ) : (grouping n c s r).Below (upperTier n c w r) := by
  have bump (i tag : ℕ) (hi : i < 4) (z : tag=0 → s.badges i=0) :
      s.badges i ≤ if tag=0 then 0 else 1 := by
    split
    · exact (z ‹_›).le
    exact fit.maxStar _ hi
  have hx := bump 1 w.tx (by decide) fit.tx
  have hy := bump 2 w.ty (by decide) fit.ty
  have hz := bump 3 w.tz (by decide) fit.tz
  have age : (if c<2 then s.pop 3 else 0) ≤ (if c<2 then w.z else 0) := by
    split
    · exact fit.z
    exact le_rfl
  have mid : (if c=0 then s.badges 3 else 0) ≤ (if c=0 ∧ w.tz≠0 then 1 else 0) := by
    split_ifs at hz ⊢ <;> omega
  simp only [Tier.Below,grouping,upperTier,fit.x,fit.y]
  omega

theorem top_forecast {n : ℕ} {s : Tier} (hs : Tier.ok n s) (k : Fin 3) (j d : ℕ) :
    forecast n k j s d ≤ forecast n k j ⟨n,3,1⟩ d :=
  Tier.Below.forecast_le ⟨hs.1,hs.2.1,Nat.add_le_add hs.2.1 hs.2.2.1⟩ n k j d

#print axioms top_forecast
#print axioms grouping_below
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
