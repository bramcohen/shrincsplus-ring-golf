import Uniform2754LightGroupFees

/-! UNTESTED. Only the singleton masks 2 and 3 use the lane
limit. Each has at most eight keys, including zero. Every other
mask uses just zero, for both ordinary and shifted coefficients. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Wide.History2754.Draws
noncomputable section
set_option maxHeartbeats 2600000

def groupKey (v : Mask) (lim : ℕ) :=
  if v = {2} ∨ v = {3} then min 11 lim else 0

theorem groupKey_eq (v : Mask) (lim : ℕ) : groupKey v lim = lateClass v lim := by
  have eq : isolated v ↔ v = {2} ∨ v = {3} := by
    constructor
    · rintro ⟨i, hi, rfl⟩
      have cases4 : i = 2 ∨ i = 3 := by omega
      rcases cases4 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact ⟨2, by decide, h⟩
      · exact ⟨3, by decide, h⟩
  simp only [lateClass, eq, groupKey]

def keyAllowed (q : ℕ) (v : Mask) (k : ℕ) : Prop :=
  k = 0 ∨ ((v = {2} ∨ v = {3}) ∧ (k ≤ 5 ∨ k = min q 10 ∨ k = 11))

theorem keyAllowed_lane (q n : ℕ) (v : Mask) (hn : n ≤ q) :
    keyAllowed q v (groupKey v (laneLimit q n)) := by
  unfold groupKey
  split
  · rename_i h
    refine Or.inr ⟨h, ?_⟩
    unfold laneLimit blockLimit
    split_ifs <;> omega
  · exact Or.inl rfl

def keyed (G : GroupCache) : GroupCache :=
  fun d m b lim v => G d m b (groupKey v lim) v

theorem cacheBound_of_keys (q : ℕ) (inc : Bool) (G : GroupCache)
    (ok : ∀ (d : Fin 4) (m : Mask), d ∈ m → ∀ b ≤ q, ∀ v k, keyAllowed q v k →
      ∀ D j a, D ≤ b → D+a ≤ q → j ≤ q →
        (if (Partial.due inc d m).card = 0 then integerGroup q d b k m v D j a
          else integerGroupG (Partial.due inc d m).card q d b k m v D j a) ≤
          G d m b k v D j a) :
    CacheBound q inc (keyed G) := by
  intro d m hd b n hb hn v D j a hD ha hj
  have same : lateClass v (groupKey v (laneLimit q n)) = lateClass v (laneLimit q n) := by
    rw [groupKey_eq]
    unfold lateClass
    split <;> omega
  have bound := ok d m hd b hb v _ (keyAllowed_lane q n v hn) D j a hD ha hj
  simpa only [keyed, integerGroup, integerGroupG, same] using bound

#print axioms cacheBound_of_keys

/-- The numeric cache can choose the class without forming a mask.
The only nonconstant lanes are bits two and three in isolation. -/
def indexLimit (v lim : ℕ) := if v = 4 ∨ v = 8 then min 11 lim else 0

theorem indexLimit_eq (v lim : ℕ) (hv : v < 16) :
    indexLimit v lim = groupKey (LightMaskList.maskOf v) lim := by
  have bit2 : LightMaskList.maskOf 4 = {2} := by decide +kernel
  have bit3 : LightMaskList.maskOf 8 = {3} := by decide +kernel
  have same : (LightMaskList.maskOf v = {2} ∨ LightMaskList.maskOf v = {3}) ↔
      (v = 4 ∨ v = 8) := by
    constructor
    · rintro (h | h)
      · exact Or.inl (LightMaskList.maskOf_inj v hv 4 (by decide) (h.trans bit2.symm))
      · exact Or.inr (LightMaskList.maskOf_inj v hv 8 (by decide) (h.trans bit3.symm))
    · rintro (rfl | rfl)
      · exact Or.inl bit2
      · exact Or.inr bit3
  simp only [groupKey, same, indexLimit]

theorem index_group_eq (r q : ℕ) (d : Fin 4) (b lim : ℕ) (m : Mask) (v D j a : ℕ)
    (hv : v < 16) :
    let w := LightMaskList.maskOf v
    let k := indexLimit v lim
    (if r = 0 then integerGroup q d b k m w D j a else integerGroupG r q d b k m w D j a) =
    (if r = 0 then integerGroup q d b lim m w D j a else integerGroupG r q d b lim m w D j a) := by
  have key : lateClass (LightMaskList.maskOf v) (indexLimit v lim) =
      lateClass (LightMaskList.maskOf v) lim := by
    rw [indexLimit_eq v lim hv, groupKey_eq]
    unfold lateClass
    split_ifs <;> omega
  simp only [integerGroup, integerGroupG, key]

#print axioms index_group_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
