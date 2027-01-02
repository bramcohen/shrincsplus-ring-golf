import Uniform2754ChainRepairGapWholeCost
import Uniform2754ChainRepairGapLevels
import Alias29ContactsPairUnit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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
end Single
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

structure Summary where
  pop : ℕ → ℕ
  badges : ℕ → ℕ

def summary (b : ℕ) (g : Fin n → Status) : Summary :=
  ⟨fun a => (atAge b g a).card,fun a => (star b g a).card⟩

def ink (u b E L : ℕ) (s : Summary) :=
  ∏ a∈range 5, colorFactor u b E L a 1 ^ (s.pop a-s.badges a) *
    colorFactor u b E L a 4 ^ s.badges a

def packed (u b n : ℕ) (s : Summary) (A : ℕ → ℕ → ℚ) :=
  let R := ink u b 1 1 s + 1
  Paired.row n R (ink u b R (R^(n+1)) s) (den u b) A

theorem ageBound (j : Fin n) (g : Fin n → Status) (b : ℕ) :
    ageAt b (g j)∈range 5 := by
  rw [mem_range]
  cases g j <;> simp only [ageAt] <;> omega

theorem paletteEq (h : Limit4 b g) (E L : ℕ) :
    (∏ j,(1+labelRate u b g j false * E + labelRate u b g j true * L)) =
      ink u b E L (summary b g) := by
  rw [←prod_fiberwise_of_maps_to (fun j _ => ageBound j g b :
    ∀ j∈univ,ageAt b (g j)∈range 5)]
  exact prod_congr rfl (fun a _ => hue (u:=u) h E L a)

theorem tabulate (hu : Width u) (hb : b < 11) (h : Limit4 b g)
    (A : ℕ → ℕ → ℚ) (pos : ∀ x y,0 ≤ A x y) :
    (∑ p : Pick (Fin n),weight g u b p * A (load p false) (load p true)) ≤
      packed u b n (summary b g) A := by
  unfold packed
  dsimp only
  let R := ink u b 1 1 (summary b g)+1
  have head : (∏ j,(1+labelRate u b g j false+labelRate u b g j true)) < R := by
    have eq := paletteEq (u:=u) h 1 1
    simp only [mul_one] at eq
    exact lt_of_eq_of_lt eq (Nat.lt_succ_self _)
  rw [←paletteEq (u:=u) h R (R^(n+1))]
  change _ ≤ Paired.row n R (code (labelRate u b g) n R) (den u b) A
  rw [rowEq n R (den u b) A (labelRate u b g) (Fintype.card_fin n).le head]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (pos ..)
  exact priceTicks _ _ (validUnit hu hb).1 _ _ _ (ticket hu hb h) p
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
