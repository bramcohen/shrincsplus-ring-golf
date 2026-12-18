import Uniform2754ChainRadiusProofTag
import Uniform2754SmallDueCapacity
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
  {g : H → Status} {w : Window} (p : Palette b g (erased w)) (h : Tagged b g w)


namespace RefinedGate
def trim (w : Window) (a c : ℕ) :=
  if (a=2 ∧ w.ty=3 ∨ a=3 ∧ w.tz=3) ∧ c=2 then 1 else c

theorem actual (h : Tagged b g w) (j : H) :
    trim w (ageAt b (g j)) (badge (g j)) = badge (g j) := by
  unfold trim
  split
  · rename_i bad
    rcases bad with ⟨⟨a,t⟩|⟨a,t⟩,eq⟩
    · exact (h.y t j a eq).elim
    · exact (h.z t j a eq).elim
  · rfl

def modified (w : Window) (A : ℕ → ℕ → ℚ) (a c : ℕ) := A a (trim w a c)

include h in
theorem dominate (A : ℕ → ℕ → ℚ) (s : ℚ)
    (mono : ∀ a : ℕ, a=2 ∨ a=3 → ∀ i j, 1  ≤  i → i  ≤  j → j  ≤  4 → A a i  ≤  A a j)
    (one : ∀ t, A 1 t = 0)
    (zero : ∀ t, A 0 t=0)
    (old : ∀ t, A 4 t ≤ s ∧ A 4 t ≤ A 3 1)
    (spare : 0 ≤ s)
    (young : 0 ≤ A 3 1 ∧ A 2 1  ≤  A 3 1)
    (j : H) :
    A (ageAt b (g j)) (badge (g j))  ≤ 
      p.assign 0 0 (modified w A 2) (modified w A 3) s j := by

  rw [← actual h j]
  refine p.dominate (modified w A) s ?_ ?_ ?_ ?_ spare ?_ j
  · intro a ha i k lo mid hi
    apply mono a ha <;> unfold trim <;> split_ifs <;> omega
  · exact fun _ => one _
  · exact fun _ => zero _
  · simpa [modified,trim] using old
  · simpa [modified,trim] using young

def allowance (p : Palette b g (erased w)) (u : ℕ) (d : Bool) (j : H) :=
  p.assign 0 0 (modified w (gate u b d) 2) (modified w (gate u b d) 3) (startRate u b) j

include h in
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
  refine e.trans (dominate p h (gate u b d) (startRate u b) ?_ ?_ ?_ ?_ ?_ ?_ j)
  · intro a ha i k _ l h
    unfold gate
    simp only [if_neg (show a ≠ 4 by omega)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (monoEnter _ _ _ _ ha l h)) (by norm_num)
  · intro i;norm_num [gate,enter]
  · intro i;norm_num [gate,enter]

  · intro i;cases d <;> norm_num [gate,enter] <;> linarith
  · unfold startRate;positivity
  · cases d <;> norm_num [gate,enter]
def permit (p : Palette b g (erased w)) (u : ℕ) (j : H) (d : Bool) :=
  p.assign 0 0 (fun c => rateUnit u b d 2 (trim w 2 c)) (fun c => rateUnit u b d 3 (trim w 3 c)) (num u b) j


include h in
theorem unitBound (hu : Width u) (hb : b<11) (j : H) (d : Bool) :
    sideRate (g j) u b (some d) * den u b ≤ permit p u j d := by
  apply le_trans (mul_le_mul_of_nonneg_right (gateLimit p h hu hb d j) (Nat.cast_nonneg _))
  unfold allowance modified permit Palette.assign
  split_ifs <;> first | (solve | simp) | exact (rateInteger hu hb _ _ _ (by decide)).le | exact (plainInteger hu hb).le

def integerBlock (w : Window) (u b q E L : ℕ) :=
  let part := fun a t => 1 + rateUnit u b false a t * E + rateUnit u b true a t * L
  let extra := 1 + num u b * E + num u b * L
  blockProduct (erased w) q 1 1 (fun c => part 2 (trim w 2 c)) (fun c => part 3 (trim w 3 c)) extra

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

theorem capacity (h : Tagged b g w) (hu : Width u) (hb : b<11) :
    Capacity g u b (Fintype.card H) (capBase w u b (Fintype.card H))
      (capCode w u b (Fintype.card H)) (den u b) := by
  obtain ⟨v⟩ := colorAll h.fit.toFullFits
  refine ⟨(validUnit hu hb).1,le_rfl,permit v u,unitBound v h hu hb,?_,?_⟩
  · rw [capBase,←coded v];simp
  exact coded v _ _ _
#print axioms capacity
end RefinedGate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
