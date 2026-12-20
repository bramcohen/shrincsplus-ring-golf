import Uniform2754HighSourceOrderedEventOrdWordAbsolute
import Uniform2754HighSourceOrderedEventOrdWordSchedule
import Uniform2754HighSourceOrderedEventOrdForestMomentBase

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass
open ForestMoment (basePrice basePrice_eq)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable (w : ℕ → Bool) (path : ℕ → Site)
    (hp : ∀ s, path (s+1) = step (path s) (w s))

def center (t : ℕ) := cc (rt path w (t-1))
def zone (t : ℕ) := window (center w path t + 1023) 4

include hp in
theorem shift_zone {t : ℕ} (ht : 1 ≤ t) (y : Coord) (hy : y ∈ zone w path t) :
    y - cc (path t) ∈ window (winCC w t + 1023) 4 := by
  obtain ⟨i,hi,rfl⟩ := mem_window.mp hy
  refine mem_window.mpr ⟨i,hi,?_⟩
  unfold center winCC
  rw [← off_rt path w hp ht]
  unfold off cc
  ring

theorem root_image {s : ℕ} (lo : 1 ≤ s) (hi : s ≤ 45) :
    (kids (fullRoots path w s)).image cc ⊆ Date.pair (2*center w path s-2) := by
  intro c hc
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨y,hy,j,rfl⟩ := (mem_kids _ _).mp hz
  rw [fullRoots,if_pos ⟨lo,hi⟩,mem_singleton] at hy
  rw [hy,cc_step]
  simp only [center,Date.pair,mem_insert,mem_singleton]
  cases j
  · right; simp
  · left; simp

private theorem geometry (z : Site) (r u : Bool) :
    Date.Aligned (2*cc (Short2755.Primary.RootGame.Alias29.step z (!r))-2) (cc (Short2755.Primary.RootGame.Alias29.step (Short2755.Primary.RootGame.Alias29.step z r) (!u))) := by
  simp only [Date.Aligned,cc_step]
  cases r <;> cases u <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,
    Bool.toNat_false,Nat.cast_one,Nat.cast_zero]
  · exact ⟨⟨1027,by decide,by decide,by push_cast; ring⟩,
      ⟨1028,by decide,by decide,by push_cast; ring⟩,
      ⟨1029,by decide,by decide,by push_cast; ring⟩,
      ⟨1030,by decide,by decide,by push_cast; ring⟩⟩
  · exact ⟨⟨1029,by decide,by decide,by push_cast; ring⟩,
      ⟨1030,by decide,by decide,by push_cast; ring⟩,
      ⟨1031,by decide,by decide,by push_cast; ring⟩,
      ⟨1032,by decide,by decide,by push_cast; ring⟩⟩
  · exact ⟨⟨1019,by decide,by decide,by push_cast; ring⟩,
      ⟨1020,by decide,by decide,by push_cast; ring⟩,
      ⟨1021,by decide,by decide,by push_cast; ring⟩,
      ⟨1022,by decide,by decide,by push_cast; ring⟩⟩
  · exact ⟨⟨1021,by decide,by decide,by push_cast; ring⟩,
      ⟨1022,by decide,by decide,by push_cast; ring⟩,
      ⟨1023,by decide,by decide,by push_cast; ring⟩,
      ⟨1024,by decide,by decide,by push_cast; ring⟩⟩

include hp in
theorem alignment {s : ℕ} (lo : 1 ≤ s) :
    Date.Aligned (2*center w path s-2) (center w path (s+1)) := by
  obtain _|s := s
  · omega
  simp only [center,Nat.add_sub_cancel,rt]
  rw [hp s]
  exact geometry _ _ _

include hp in
theorem envelope_shift (i : Fin 31) (c : Coord) :
    env w i (c - cc (path (i.val+11))) =
      Date.WordRecur.envelope i (.word (w (i.val+10)) (w (i.val+11))) (2*center w path (i.val+10)-2) (center w path (i.val+11)) c := by
  let t := i.val+11
  have hroot : cc (rt path w (t-2)) = parentCC w t + (-2*zc (path (t-1))) -
      ((w (t-1)).toNat : Coord) := by
    have he := off_rt path w hp (t:=t-1) (by unfold t; omega)
    unfold off at he
    unfold cc parentCC
    rw [← he,show t-1-1 = t-2 by omega]
    ring
  have hs := step_zc (path (t-1)) (w (t-1))
  rw [← hp (t-1),Nat.sub_add_cancel (by unfold t; omega)] at hs
  have hr : 2*parentCC w t-2+34-(c-cc (path t)) =
      2*cc (rt path w (t-2))-2+34-c := by
    rw [hroot]
    unfold cc
    rw [hs]
    ring
  have hw : winCC w t+1031-(c-cc (path t)) = cc (rt path w (t-1))+1031-c := by
    unfold winCC
    rw [← off_rt path w hp (by unfold t; omega)]
    unfold off cc
    ring
  unfold env Date.WordRecur.envelope center
  dsimp only
  rw [hr,hw,show t-2 = i.val+10-1 by unfold t; omega]


variable (p : Forest.FPar) (rateOK : RatesOK p.q (rowR p.u p.z) (Frow (ForestMass.weight p)))

def base : Schedule where
  lam := 6
  xi := 6
  kap := ForestMoment.basePrice
  region := zone w path
  w := fun _ => 1438/100000
  B := fun t => 1+(rowB p t : ℝ)
  orph := absolute w p path
  rootKid := fun t => kids (fullRoots path w (t-1))
  hlam := by norm_num
  hxi := by norm_num
  hkap := by
    intro t
    unfold ForestMoment.basePrice
    split
    · exact zero_le_one.trans (by exact_mod_cast kapF_ge_one _)
    · exact zero_le_one
  hw := fun _ => by norm_num
  hB := fun t => add_nonneg zero_le_one (by exact_mod_cast (show 0 ≤ rowB p t from le_max_right _ _))
  horph := background_nonneg rateOK (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) 46


variable {u : Data} (hrate : Rates u p) (ok : Valid u) (hkRate : ∀ t, u.kap t = price t)

include hp hrate ok hkRate in
theorem base_normalizer : (base w path p rateOK).normalizer 32 9 ≤ 1037172/1000000 := by
  apply full_normalizer w path hp hrate ok hkRate
  · rfl
  · intro i
    change (6:ℝ) * (1438/100000) = (gasU:ℝ)
    norm_num [gasU]
  · exact basePrice_eq
  · intro i
    change 1 + (rowB p (i.val+10) : ℝ) = _
    rw [rowB_eq p (by omega)]
  · intro i
    funext z
    unfold base absolute
    simp only
    exact background_eq p path w hp (by omega) z
  · intro i
    exact Subset.rfl
  · intro i
    exact shift_zone w path hp (by omega)

#print axioms base_normalizer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
