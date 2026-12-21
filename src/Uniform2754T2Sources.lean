import JoinedAgeLinear
import JoinedAgeGateEq

/-!
Source obligations for the large-load checks. A single menu function is
shared across every use, including the initial charges. Its coefficients
are free integer witnesses. No floating fit has to be trusted.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
namespace Sources

def domain (q : ℕ) (w : Window) : Prop :=
  Reuse.Later.valid w q ∧ w.tx < 4 ∧ w.ty < 4 ∧ w.tz < 4 ∧
    (w.x = 0 → w.tx = 0) ∧ (w.y = 0 → w.ty = 0) ∧ (w.z = 0 → w.tz = 0)

abbrev Menu := ℕ → ℕ → ℕ
def groupOf (h : Bool) (k : ℕ) := 3*h.toNat + min k 2
def S : ℕ := 2^24
def H (q : ℕ) := 2^164 * S^q

def total (n : ℕ) := n + 8*(n-1)*n*(2*n-1)/6

def addr (q : ℕ) (h : Bool) (w : Window) :=
  let D := q-w.k
  let before := total (q+1) - total (D+1)
  let px := if w.x=0 then 0 else 1+4*D+4*(w.x-1)*(1+4*D-2*w.x)
  let py := (if w.x=0 then 1 else 4)*(4*w.y-3)
  6+2*(before+px+py+w.tx*(if w.y=0 then 1 else 4)+w.ty)+h.toNat

def L7 (q : ℕ) (data : ℕ → ℕ) (h : Bool) (w : Window) :=
  data (addr q h w) / 2^(192*(4*w.z-3+w.tz)) % 2^192

def Menu7 (p : Menu) (data : ℕ → ℕ) : Prop :=
  ∀ g < 6, ∀ j < 68, data g / 2^(128*j) % 2^128 =
    if j < 4 then p g j else p g j / 2^68

def MenuPair (q : ℕ) (p next : Menu) (data : ℕ → ℕ) : Prop :=
  ∀ g < 6, ∀ j < 68,
    data (48*(q+1)+g) / 2^(256*j) % 2^256 = p g j ∧
    data (48*(q+1)+6+g) / 2^(256*j) % 2^256 = next g j

def matrixDigit (width : ℕ) (data : ℕ → ℕ) (row col : ℕ) :=
  data row / 2^(width*col) % 2^width

def P (q : ℕ) (p : Menu) : Paired.Duty.Numeric.Kernel := fun h _ w =>
  let a := p (groupOf h w.k)
  a (4 + 16*w.tx + 4*w.ty + w.tz) * a 0 ^ w.k * a 1 ^ w.x *
    a 2 ^ w.y * a 3 ^ w.z * S ^ (q-w.k-w.x-w.y-w.z)

def charge (i : Fin 3) (q : ℕ) (h : Bool) (w : Window) :=
  fourFast gridUnit i q h true w

/-- Digit L includes the 3999. The unmodified generator omits two tails.
    A correction must be included in L and in its price test if needed. -/
def TerminalSource (q : ℕ) (L : Bool → Window → ℕ) : Prop :=
  ∀ (i : Fin 3) h w, domain q w →
    3999 * 2^144 * charge i q h w ≤ L h w * rowUnit gridUnit q

def TerminalPrice (q : ℕ) (p : Menu) (L : Bool → Window → ℕ) : Prop :=
  ∀ h w, domain q w → L h w * H q ≤ 4000 * 2^144 * P q p h true w

/-- Separate first-payment source. It does not occur in fourFast. -/
def FirstSource (q : ℕ) (L : Window → ℕ) : Prop :=
  ∀ (i : Fin 3) w, domain q w →
    2^144 * (∑ d, fast 5 gridUnit i q d false true w) ≤ L w * rowUnit gridUnit q

def arrival (u b q : ℕ) (w : Window) (n e : ℕ) :=
  JoinedAge.Gate.word (den u b) (num u b) q w.k w.x w.y w.z w.ty w.tz (e+(q+1)*(n-e))

theorem arrival_eq (u b q : ℕ) (w : Window) (n e : ℕ) :
    arrival u b q w n e = incomingWord u b q w (e+(q+1)*(n-e)) :=
  JoinedAge.Gate.word_eq w u b q _

/-- Before normalization and reversal, the literal at address
    ((2*k+h)*6+g)*4+d and position n*(n+1)/2+e. -/
def raw (u b q : ℕ) (next : Menu) (k : ℕ) (h : Bool) (g d n e : ℕ) :=
  let c := k+n
  let a := next g
  (∑ s ∈ range (c+1), ∑ j : Bool, ∑ t : Fin 4,
    if groupOf j s = g ∧ (if s = c then 0 else t.val) = d then
      slicedWord 5 u b k e (n-e) s h true j t * a 0 ^ s * a 1 ^ (c-s)
    else 0) * S^(q-c) * 4096^(q-n) * (16*radix b)^(q-c)

def MatrixSource (u b q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ) : Prop :=
  ∀ k, ∀ h : Bool, ∀ g < 6, ∀ d < 4, ∀ n ≤ 8, k+n ≤ q → ∀ e ≤ n,
    raw u b q next k h g d n e ≤ digit (((2*k+h.toNat)*6+g)*4+d) (n*(n+1)/2+e)

/-- The coefficient of runs starts at 2^32. The factor removed from
    the arrival polynomial is paid back in advanceUnit. -/
def ProfileSource (u b q : ℕ) (coeff : Window → ℕ → ℕ → ℕ) : Prop :=
  ∀ w, domain q w → ∀ n ≤ 8, w.k+w.x+n ≤ q → ∀ e ≤ n,
    2^32 * arrival u b q w n e ≤ coeff w n e * (den u b / 4096)^n

def cost (u b q : ℕ) (next : Menu) (h : Bool) (w : Window) (n : ℕ) :=
  slicedCost 5 u b q w h true (incomingWord u b q w) (P q next) n

def budget (u b q : ℕ) (p : Menu) (h : Bool) (w : Window) :=
  advanceUnit u b q 1 * P q p h true w

def Stage (u b q : ℕ) (p next : Menu) : Prop :=
  ∀ h w, domain q w → 999 * (∑ n ∈ range (q+1), cost u b q next h w n) ≤
    1000 * budget u b q p h w

theorem stage_of_parts (u b q : ℕ) (p next : Menu)
    (cap : ∀ h w, domain q w →
      1999 * (∑ n ∈ range (q+1), if n ≤ 8 then cost u b q next h w n else 0) ≤
        2000 * budget u b q p h w)
    (tail : ∀ h w, domain q w →
      2000 * (∑ n ∈ range (q+1), if n ≤ 8 then 0 else cost u b q next h w n) ≤
        budget u b q p h w) :
    Stage u b q p next := by
  intro h w hw
  have splitSum : (∑ n ∈ range (q+1), cost u b q next h w n) =
      (∑ n ∈ range (q+1), if n ≤ 8 then cost u b q next h w n else 0) +
      (∑ n ∈ range (q+1), if n ≤ 8 then 0 else cost u b q next h w n) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => by split <;> simp
  rw [splitSum]
  have hc := cap h w hw
  have ht := tail h w hw
  omega


theorem terminal_bound {q : ℕ} {p : Menu} {L : Bool → Window → ℕ}
    (src : TerminalSource q L) (test : TerminalPrice q p L)
    (i : Fin 3) (h : Bool) (w : Window) (hw : domain q w) :
    3999 * charge i q h w * H q ≤ 4000 * P q p h true w * rowUnit gridUnit q := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^144 by positivity)
  calc
    _ = 3999 * 2^144 * charge i q h w * H q := by ring
    _ ≤ L h w * rowUnit gridUnit q * H q := Nat.mul_le_mul_right _ (src i h w hw)
    _ = L h w * H q * rowUnit gridUnit q := by ring
    _ ≤ 4000 * 2^144 * P q p h true w * rowUnit gridUnit q :=
      Nat.mul_le_mul_right _ (test h w hw)
    _ = _ := by ring

/-- The four d terms have to be added before comparison against L. -/
theorem charge_eq (i : Fin 3) (q : ℕ) (h : Bool) (w : Window) :
    charge i q h w = ∑ d : Fin 4, ∑ x ∈ range ((q+1)^2),
      rowWeight q (Event.width i) w x *
        WideFinal.contracted 5 gridUnit i q d h false w (x%(q+1)) (x/(q+1)) := rfl

end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
namespace Sources

theorem closed {w : Window} {q c s : ℕ} (hw : domain q w) (hc : w.x+c ≤ q)
    (hs : s ≤ c) (t : Fin 4) :
    domain q (Paired.Duty.fullStep w q c s (if s=c then 0 else t.val)) := by
  simp only [domain, Reuse.Later.valid, Paired.Duty.fullStep] at hw ⊢
  split_ifs <;> omega

theorem lift_pass {q u b A B : ℕ} {F G : Paired.Duty.Numeric.Kernel}
    (bound : ∀ h w, domain q w → A * F h true w ≤ B * G h true w)
    (i j : Bool) (w : Window) (hw : domain q w) :
    A * slicedPass 5 u b q w i j F ≤ B * slicedPass 5 u b q w i j G := by
  unfold slicedPass
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun n _ => ?_
  unfold slicedCost
  split
  · rename_i good
    rw [mul_left_comm A, mul_left_comm B]
    refine Nat.mul_le_mul_left _ ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun h _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [mul_left_comm A, mul_left_comm B]
    have lt := mem_range.mp hs
    exact Nat.mul_le_mul_left _ (bound h _ (closed hw (by omega) (by omega) t))
  · simp

/-- The final comparison may use a tighter multiplier than the six steps.
    Menus are indexed by the number of steps back from the terminal. -/
theorem chain {q a b : ℕ} {i : Fin 3} {p : ℕ → Menu}
    (base : ∀ h w, domain q w →
      a * charge i q h w * H q ≤ b * P q (p 0) h true w * rowUnit gridUnit q)
    (step : ∀ m < 6, Stage (Event.width i) (7-(m+1)) q (p (m+1)) (p m))
    (m : ℕ) (hm : m ≤ 6) (h : Bool) (w : Window) (hw : domain q w) :
    (a * 999^m * H q) *
        slicedRoll 5 (Event.width i) q (fourFast gridUnit i q) m h true w ≤
      (b * 1000^m * rollUnit (Event.width i) q (rowUnit gridUnit q) m) *
        P q (p m) h true w := by
  induction m generalizing h w with
  | zero =>
    simp only [pow_zero, mul_one, slicedRoll, rollUnit]
    rw [mul_right_comm a, mul_right_comm b]
    exact base h w hw
  | succ m ih =>
    let u := Event.width i
    let r := 7-(m+1)
    let V := rollUnit u q (rowUnit gridUnit q) m
    let G := slicedRoll 5 u q (fourFast gridUnit i q) m
    have pass : (a * 999^m * H q) * slicedPass 5 u r q w h true G ≤
        (b * 1000^m * V) * slicedPass 5 u r q w h true (P q (p m)) :=
      lift_pass (ih (by omega)) h true w hw
    have check : 999 * slicedPass 5 u r q w h true (P q (p m)) ≤
        1000 * (advanceUnit u r q 1 * P q (p (m+1)) h true w) :=
      step m (by omega) h w hw
    rw [slicedRoll, rollUnit]
    change a * 999^(m+1) * H q * slicedPass 5 u r q w h true G ≤
      b * 1000^(m+1) * advanceUnit u r q V * P q (p (m+1)) h true w
    calc
      _ = 999 * ((a * 999^m * H q) * slicedPass 5 u r q w h true G) := by ring
      _ ≤ 999 * ((b * 1000^m * V) * slicedPass 5 u r q w h true (P q (p m))) :=
        Nat.mul_le_mul_left _ pass
      _ = (b * 1000^m * V) * (999 * slicedPass 5 u r q w h true (P q (p m))) := by ring
      _ ≤ (b * 1000^m * V) * (1000 * (advanceUnit u r q 1 * P q (p (m+1)) h true w)) :=
        Nat.mul_le_mul_left _ check
      _ = _ := by unfold advanceUnit; ring

end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
