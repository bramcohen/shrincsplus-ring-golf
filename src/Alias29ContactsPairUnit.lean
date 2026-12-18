import Alias29ContactsPairGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 11000

variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {w : Window} (p : Palette b g w)

def rateUnit (u b : ℕ) (d : Bool) (a t : ℕ) :=
  enter a (if d then 2 else 0) t * (den u b / 4096)
def spareUnit (w : Window) (u b : ℕ) (d : Bool) :=
  if boostSpare w d then den u b / 2048 else num u b
def permit (p : Palette b g w) (u : ℕ) (j : H) (d : Bool) :=
  p.assign 0 0 (rateUnit u b d 2) (rateUnit u b d 3) (spareUnit w u b d) j

theorem validUnit (hu : Width u) (hb : b<11) : 0<den u b ∧ 4096 ∣ den u b := by
  rcases hu with rfl|rfl|rfl <;> unfold den <;> split_ifs <;> decide

theorem rateInteger (hu : Width u) (hb : b<11) (d : Bool) (a t : ℕ) (l : a≠4) :
    gate u b d a t * den u b = rateUnit u b d a t := by
  rw [gate,if_neg l,rateUnit,Nat.cast_mul,Nat.cast_div (validUnit hu hb).2 (by positivity : (4096:ℚ)≠0)]
  norm_num;ring

theorem spareInteger (hu : Width u) (hb : b<11) (d : Bool) :
    spareGate w u b d * den u b = spareUnit w u b d := by
  obtain ⟨x,y⟩ := validUnit hu hb
  have z : (0:ℚ) < den u b := by exact_mod_cast x
  have q := dvd_trans (by decide : 2048 ∣ 4096) y
  unfold spareGate spareUnit startRate
  split
  · rw [Nat.cast_div q (by positivity : (2048:ℚ)≠0)]
    norm_num;ring
  rw [div_mul_cancel₀ _ z.ne']

theorem unitBound (hu : Width u) (hb : b<11) (j : H) (d : Bool) :
    sideRate (g j) u b (some d) * den u b ≤ permit p u j d := by
  apply le_trans (mul_le_mul_of_nonneg_right (gateLimit p hu hb d j) (Nat.cast_nonneg _))
  unfold allowance permit Palette.assign
  split_ifs <;> first | (solve | simp) | exact (rateInteger hu hb _ _ _ (by decide)).le | exact (spareInteger hu hb _).le

def integerBlock (w : Window) (u b q E L : ℕ) :=
  let part := fun a t => 1 + rateUnit u b false a t * E + rateUnit u b true a t * L
  let extra := 1 + spareUnit w u b false * E + spareUnit w u b true * L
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

theorem capacity (h : Fits b g w) (hu : Width u) (hb : b<11) :
    Capacity g u b (Fintype.card H) (capBase w u b (Fintype.card H))
      (capCode w u b (Fintype.card H)) (den u b) := by
  obtain ⟨v⟩ := colorAll h
  refine ⟨(validUnit hu hb).1,le_rfl,permit v u,unitBound v hu hb,?_,?_⟩
  · rw [capBase,←coded v];simp
  exact coded v _ _ _
#print axioms capacity
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
