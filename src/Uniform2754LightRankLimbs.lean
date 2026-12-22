import Uniform2754LightKeyBank

/-! UNTESTED. Cache by total and limb address. A limb is independent
of the requested mask. Zero signs need no limb read. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Bands.Cohorts.ChainRim
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Uniform2754.ChainRimPack (cell)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace FeeArrays

abbrev Limbs := ℕ → Fin 16 → ℕ → ℕ

def mix (L : Limbs) (n i : ℕ) (v : Fin 16) : ℤ :=
  ((List.finRange 16).map fun x =>
    let z := mixSign v x
    if z = 0 then (0 : ℤ) else z * (L n x i : ℤ)).sum

def ranks (L : Limbs) : RankRows :=
  fun s v p y c =>
    let n := s+p
    upwards (mix L n (c+cell n (p-y) y) ⟨v%16, Nat.mod_lt _ (by decide)⟩)
      (unitScale 8 n (p-y) y) (2^500)

theorem mix_eq (L : Limbs) (n i : ℕ) (v : Fin 16)
    (h : ∀ x, L n x i = wordLimb ((HistU16B8N1.catalogue x).read false n) i) :
    mix L n i v = signedAt (fun x => (HistU16B8N1.catalogue x).read false n) v i := by
  unfold mix signedAt
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases hz : mixSign v x = 0 <;> simp only [hz, if_true, if_false, zero_mul, h]

theorem ranks_eq (q : ℕ) (L : Limbs)
    (h : ∀ n ≤ q, ∀ x i, i < (n+1)^3 →
      L n x i = wordLimb ((HistU16B8N1.catalogue x).read false n) i)
    (s v p y : ℕ) (hv : v < 16) (_hp : p ≤ 25) (hy : y ≤ p) (hn : s+p ≤ q)
    (c : ℕ) (hc : c ≤ s+p) :
    ranks L s v p y c = directRank (2^500) s (LightMaskList.maskOf v) p y c := by
  have addr : c+cell (s+p) (p-y) y < (s+p+1)^3 := by
    let n := s+p
    have a : (n+1)*y ≤ (n+1)*n := Nat.mul_le_mul_left _ (by unfold n; omega)
    have b : (n+1)*(p-y+(n+1)*y) ≤ (n+1)*(n+(n+1)*n) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (by unfold n; omega) a)
    unfold cell
    calc
      _ ≤ n+(n+1)*(n+(n+1)*n) := Nat.add_le_add hc b
      _ < (n+1)^3 := by nlinarith
  have slot : maskSlot (LightMaskList.maskOf v) = ⟨v%16, Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext
    change (maskSlot (LightMaskList.maskOf v)).val = v%16
    rw [Nat.mod_eq_of_lt hv]
    exact LightMaskList.maskOf_inj _ (maskSlot (LightMaskList.maskOf v)).isLt v hv
      (maskSlot_ok (LightMaskList.maskOf v))
  simp only [ranks, directRank, if_pos hc, finalCost, numerator, slot]
  exact congrArg (fun z => upwards z (unitScale 8 (s+p) (p-y) y) (2^500))
    (mix_eq L _ _ _ (fun x => h _ hn x _ addr))

#print axioms ranks_eq
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
