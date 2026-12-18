import Uniform2754ChainRepairGapWholeCost
import Uniform2754ChainRepairGapLevels
import Alias29ContactsPairUnit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

def rgb (u b e t : ℕ) (d : Bool) :=
  if e=4 then num u b else rateUnit u b d e t

def labelRate (u b : ℕ) (g : Fin n → Status) (j : Fin n) :=
  rgb u b (ageAt b (g j)) (badge (g j))

theorem ticket (hu : Width u) (hb : b < 11) (h : Limit4 b g) (j : Fin n) (d : Bool) :
    sideRate (g j) u b (some d) * den u b ≤ labelRate u b g j d := by
  have z := h.1.1 j
  have t := (legalAge z).1
  have e : sideRate (g j) u b (some d) ≤ Paired.gate u b d (ageAt b (g j)) (badge (g j)) := by
    rw [sideRate]
    split
    · rename_i y;rw [t.mpr y];norm_num [Paired.gate,enter]
    rename_i y
    simpa only [Paired.gate,tariff,if_neg (mt t.mp y)] using tariffRate hu hb z (if d then 2 else 0)
  refine (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)).trans ?_
  rw [labelRate,rgb]
  split
  · rename_i q
    rw [Paired.gate,if_pos q,startRate,div_mul_cancel₀ _ (by exact_mod_cast (validUnit hu hb).1.ne')]
  exact (rateInteger hu hb d _ _ (by assumption)).le

def colorFactor (u b E L a t : ℕ) :=
  1 + rgb u b a t false * E + rgb u b a t true * L

def paint (u b E L : ℕ) (g : Fin n → Status) (e : ℕ) :=
  colorFactor u b E L e 1 ^ ((atAge b g e).card-(star b g e).card) *
    colorFactor u b E L e 4 ^ (star b g e).card

theorem hue (h : Limit4 b g) (E L e : ℕ) :
    (∏ j∈atAge b g e,colorFactor u b E L (ageAt b (g j)) (badge (g j))) =
      paint u b E L g e := by
  unfold paint
  let A := atAge b g e
  let T := star b g e
  have sub : T ⊆ A := filter_subset ..
  rw [←prod_sdiff sub,←card_sdiff_of_subset sub]
  congr 1
  · refine (prod_congr rfl ?_).trans (prod_const (b:=colorFactor u b E L e 1))
    intro j m
    obtain ⟨p,y⟩ := mem_sdiff.mp m
    have q : badge (g j) ≠ 4 := fun he => y (mem_filter.mpr ⟨p,he⟩)
    have v := h.2 j
    have l := (legalAge (h.1.1 j)).2
    rw [(mem_filter.mp p).2,show badge (g j)=1 by omega]
  refine (prod_congr rfl ?_).trans (prod_const (b:=colorFactor u b E L e 4))
  intro j m
  obtain ⟨p,y⟩ := mem_filter.mp m
  rw [(mem_filter.mp p).2,y]
#print axioms hue
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
