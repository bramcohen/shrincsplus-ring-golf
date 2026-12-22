import Uniform2754LightColdGroup

/-! UNTESTED. For the owners 2 and 3 the cold rows do not read the cold budget `w.z` nor the cold tag `w.tz`: the owner
bill forces both cold flags to be false (the cold budget is `0` there), the flag set then reads the tags only through
the hot and warm codes (`tx`, `ty`), and `upperProfile` uses `0` for the cold count.  So `coldRows q 2` and
`coldRows q 3` are the same for `w` and for `w` with `z` and `tz` zeroed.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open scoped Classical
noncomputable section

def zeroCold (w : Window) : Window := {w with z := 0, tz := 0}

private theorem billFlag_cold_free (n : ℕ) (d : Fin 4) (hd : ¬ d.val ≤ 1) (E L : ℕ) (f : _)
    (w₁ w₂ : Window) (hk : w₁.k = w₂.k) (hx : w₁.x = w₂.x) (hy : w₁.y = w₂.y)
    (htx : w₁.tx = w₂.tx) (hty : w₁.ty = w₂.ty) (h : billFlag n d w₁ E L f) :
    billFlag n d w₂ E L f := by
  rcases h with ⟨⟨hh, hw, hc, hn, p0, p1, p2, p3, p4, p5⟩, hz⟩
  rw [if_neg hd] at hz
  have z4 : f 4 = false := by
    cases e : f 4
    · rfl
    · rw [e] at hz; simp at hz
  have z5 : f 5 = false := by
    cases e : f 5
    · rfl
    · rw [e] at hz; simp at hz
  have pe : ∀ c : Code, (tier c = 1 ∨ tier c = 2) → permitted w₁ c → permitted w₂ c := by
    intro c hc
    rcases hc with hc | hc <;> simp only [permitted, tagAt, hc, htx, hty] <;> simp
  unfold billFlag legalFlag
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hx]; exact hh
  · rw [← hy]; exact hw
  · rw [z4, z5]; simp
  · rw [← hk, ← hx]; exact hn
  · exact fun h => pe _ (Or.inl (by decide)) (p0 h)
  · exact fun h => pe _ (Or.inl (by decide)) (p1 h)
  · exact fun h => pe _ (Or.inr (by decide)) (p2 h)
  · exact fun h => pe _ (Or.inr (by decide)) (p3 h)
  · exact fun h => by rw [z4] at h; exact absurd h (by simp)
  · exact fun h => by rw [z5] at h; exact absurd h (by simp)
  · rw [if_neg hd]; exact hz

theorem coldRows_zeroCold (n : ℕ) (d : Fin 4) (hd : ¬ d.val ≤ 1) (w : Window) (E L x y : ℕ) :
    coldRows n d w E L x y = coldRows n d (zeroCold w) E L x y := by
  have hc : WideFinal.choices n d w E L away = WideFinal.choices n d (zeroCold w) E L away := by
    unfold WideFinal.choices
    refine Finset.filter_congr fun a _ => ⟨fun h => ?_, fun h => ?_⟩
    · exact billFlag_cold_free n d hd E L _ w (zeroCold w) rfl rfl rfl rfl rfl h
    · exact billFlag_cold_free n d hd E L _ (zeroCold w) w rfl rfl rfl rfl rfl h
  unfold coldRows
  rw [hc]
  refine Finset.sup_congr rfl fun a _ => ?_
  unfold upperProfile
  simp only [if_neg hd]
  rfl

#print axioms coldRows_zeroCold
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
