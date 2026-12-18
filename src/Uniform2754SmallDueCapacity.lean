import Uniform2754SmallDueFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {w : Window} (p : Palette b g w)

def allowance (p : Palette b g w) (u : ℕ) (d : Bool) (j : H) :=
  p.assign 0 0 (gate u b d 2) (gate u b d 3) (startRate u b) j

theorem gateLimit (hu : Width u) (hb : b<11) (d : Bool) (j : H) :
    sideRate (g j) u b (some d)  ≤  allowance p u d j := by
  have v := p.h.reach.1 j
  have y := smallStart hu hb
  have t := (legalAge v).1
  have e : sideRate (g j) u b (some d)  ≤  gate u b d (ageAt b (g j)) (badge (g j)) := by
    rw [sideRate]
    split
    · rename_i z;rw [t.mpr z];norm_num [gate,enter]
    rename_i z
    have l := tariffRate hu hb v (if d then 2 else 0)
    simpa only [gate,tariff,if_neg (mt t.mp z)] using l
  refine e.trans (p.dominate (gate u b d) (startRate u b) ?_ ?_ ?_ ?_ ?_ ?_ j)
  · intro a ha i k _ l h
    unfold gate
    simp only [if_neg (show a ≠ 4 by omega)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (monoEnter _ _ _ _ ha l h)) (by norm_num)
  · intro i;norm_num [gate,enter]
  · intro i;norm_num [gate,enter]

  · intro i;cases d <;> norm_num [gate,enter] <;> linarith
  · unfold startRate;positivity
  · cases d <;> norm_num [gate,enter]
def permit (p : Palette b g w) (u : ℕ) (j : H) (d : Bool) :=
  p.assign 0 0 (rateUnit u b d 2) (rateUnit u b d 3) (num u b) j


theorem plainInteger (hu : Width u) (hb : b<11) :
    startRate u b * den u b = num u b := by
  have z : (0:ℚ) < den u b := by exact_mod_cast (validUnit hu hb).1
  exact div_mul_cancel₀ _ z.ne'
theorem unitBound (hu : Width u) (hb : b<11) (j : H) (d : Bool) :
    sideRate (g j) u b (some d) * den u b ≤ permit p u j d := by
  apply le_trans (mul_le_mul_of_nonneg_right (gateLimit p hu hb d j) (Nat.cast_nonneg _))
  unfold allowance permit Palette.assign
  split_ifs <;> first | (solve | simp) | exact (rateInteger hu hb _ _ _ (by decide)).le | exact (plainInteger hu hb).le

def integerBlock (w : Window) (u b q E L : ℕ) :=
  let part := fun a t => 1 + rateUnit u b false a t * E + rateUnit u b true a t * L
  let extra := 1 + num u b * E + num u b * L
  blockProduct w q 1 1 (part 2) (part 3) extra

theorem coded (u E L : ℕ) :
    (∏ j, (1 + permit p u j false * E + permit p u j true * L)) =
      integerBlock w u b (Fintype.card H) E L := by
  unfold integerBlock
  apply p.factor
  intro j
  unfold permit Palette.assign
  split_ifs <;> simp

def capBase (w : Window) (u b q : ℕ) := 1 + integerBlock w u b q 1 1
def capCode (w : Window) (u b q : ℕ) :=
  let R := capBase w u b q
  integerBlock w u b q R (R^(q+1))

theorem capacity (h : FullFits b g w) (hu : Width u) (hb : b<11) :
    Capacity g u b (Fintype.card H) (capBase w u b (Fintype.card H))
      (capCode w u b (Fintype.card H)) (den u b) := by
  obtain ⟨v⟩ := colorAll h
  refine ⟨(validUnit hu hb).1,le_rfl,permit v u,unitBound v hu hb,?_,?_⟩
  · rw [capBase,←coded v];simp
  exact coded v _ _ _
#print axioms capacity
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
