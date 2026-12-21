import Uniform2754LightDigitPacked
import Uniform2754LightDotLoop

/-! UNTESTED. Consume the arrival word from the low end, dividing
once per field. Only active nonzero fields request a tariff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 1800000

def consumeDigits (B : ℕ) (price : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, v, i => price i (v % B) + consumeDigits B price n (v / B) (i+1)

theorem consumeDigits_eq (B : ℕ) (price : ℕ → ℕ → ℕ) (n v i : ℕ) :
    consumeDigits B price n v i =
      ∑ j ∈ range n, price (i+j) (_root_.Alias29.Radix.unpack B v j) := by
  induction n generalizing v i with
  | zero => simp [consumeDigits]
  | succ n ih =>
    rw [consumeDigits, ih, sum_range_succ', Nat.add_zero, Nat.add_comm]
    refine congrArg (· + price i (v % B)) ?_
    refine sum_congr rfl fun j _ => ?_
    rw [show _root_.Alias29.Radix.unpack B v (j+1) = _root_.Alias29.Radix.unpack B (v/B) j from rfl, show i+1+j = i+(j+1) by omega]

def sparseDot (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) :=
  let B := Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q
  let v := Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q
  consumeDigits B (fun x digit =>
    if w.k+w.x+x%(q+1)+x/(q+1) ≤ q then
      lanePay digit (fun _ => tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)))
    else 0) ((q+1)^2) v 0

theorem sparseDot_eq (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) :
    sparseDot i q h j w = dotLoop i q h j w := by
  simp only [sparseDot, consumeDigits_eq, Nat.zero_add, lanePay_eq, dotLoop_eq, digitArrival]

#print axioms sparseDot_eq
open _root_.Uniform2754.LightDigitDot

/-- The packed certificate and the rolling evaluator compute the same window total. -/
theorem packedProduct_eq_sparseDot (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) {R C : ℕ}
    (hp : ∀ x < (q+1)^2, tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)) ≤ C)
    (big : (∑ x ∈ range ((q+1)^2), digitLane i q w x) * C < R) :
    _root_.Alias29.Radix.unpack R
      (_root_.Alias29.Radix.encode R ((q+1)^2) (digitLane i q w) *
        _root_.Alias29.Radix.encode R ((q+1)^2)
          (revPrice ((q+1)^2) (fun x => tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)))))
      ((q+1)^2 - 1) = sparseDot i q h j w := by
  have zero : ∀ x, (q+1)^2 ≤ x → digitLane i q w x = 0 := by
    intro x hx
    simp [digitLane, Nat.not_lt.mpr hx]
  rw [_root_.Uniform2754.LightDigitDot.extract (by positivity) _ _ zero hp big,
    sparseDot_eq, dotLoop_eq]
  refine sum_congr rfl fun x hx => ?_
  simp only [digitLane, mem_range.mp hx, true_and, JoinedAge.Gate.word_eq, digitArrival]
  rw [ite_mul, zero_mul]

theorem packedCheck_iff_sparseDot (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) (limit : ℕ) :
    PackedCheck i q h j w limit ↔
      2^144 * sparseDot i q h j w ≤ limit * vDen gridUnit q w (q-w.k-w.x) 0 := by
  constructor
  · rintro ⟨R, C, hp, big, check⟩
    rw [packedProduct_eq_sparseDot i q h j w hp big] at check
    exact check
  · intro check
    let price := fun x : ℕ => tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1))
    let C := ∑ x ∈ range ((q+1)^2), price x
    let R := (∑ x ∈ range ((q+1)^2), digitLane i q w x) * C + 1
    have hp : ∀ x < (q+1)^2, price x ≤ C := fun x hx =>
      single_le_sum (f := price) (fun _ _ => Nat.zero_le _) (mem_range.mpr hx)
    have big : (∑ x ∈ range ((q+1)^2), digitLane i q w x) * C < R := Nat.lt_succ_self _
    refine ⟨R, C, hp, big, ?_⟩
    rw [packedProduct_eq_sparseDot i q h j w hp big]
    exact check

#print axioms packedCheck_iff_sparseDot
/-- Divide the word once at a block boundary instead of peeling the whole high
part once for every low digit. The input need not fit in n+m fields. -/
theorem consumeDigits_split (B : ℕ) (price : ℕ → ℕ → ℕ) (n m v i : ℕ) :
    consumeDigits B price n (v % B^n) i +
      consumeDigits B price m (v / B^n) (i+n) =
    consumeDigits B price (n+m) v i := by
  induction n generalizing v i with
  | zero => simp [consumeDigits]
  | succ n ih =>
    rw [Nat.succ_add, consumeDigits, consumeDigits B price (Nat.succ (n+m)),
      pow_succ', Nat.mod_mod_of_dvd v (dvd_mul_right B (B^n)),
      Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul, Nat.add_assoc,
      show i+n.succ = i+1+n by omega, ih]

def splitDigits (B : ℕ) (price : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, n, v, i => consumeDigits B price n v i
  | d+1, n, v, i =>
    if v = 0 then 0 else
    let k := n / 2
    let p := B^k
    splitDigits B price d k (v % p) i +
      splitDigits B price d (n-k) (v / p) (i+k)

theorem splitDigits_eq (B : ℕ) (price : ℕ → ℕ → ℕ) (hz : ∀ x, price x 0 = 0)
    (d n v i : ℕ) : splitDigits B price d n v i = consumeDigits B price n v i := by
  have empty : ∀ l x, consumeDigits B price l 0 x = 0 := by
    intro l
    induction l with
    | zero => intro x; rfl
    | succ l ih => intro x; simp [consumeDigits, hz, ih]
  induction d generalizing n v i with
  | zero => rfl
  | succ d ih =>
    by_cases h : v = 0
    · subst v
      simp only [splitDigits, if_true, empty]
    · simp only [splitDigits, if_neg h, ih, consumeDigits_split,
        Nat.add_sub_of_le (Nat.div_le_self n 2)]

/-- A tunable split depth for comparing reduction costs on the same check. -/
def splitDot (d : ℕ) (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) :=
  let B := Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q
  let v := Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q
  splitDigits B (fun x digit =>
    if w.k+w.x+x%(q+1)+x/(q+1) ≤ q then
      lanePay digit (fun _ => tariffPrice gridUnit i q h j w (x%(q+1)) (x/(q+1)))
    else 0) d ((q+1)^2) v 0

theorem splitDot_eq (d : ℕ) (i : Fin 3) (q : ℕ) (h j : Bool) (w : Window) :
    splitDot d i q h j w = sparseDot i q h j w := by
  unfold splitDot sparseDot
  apply splitDigits_eq
  intro x
  simp [lanePay]

#print axioms splitDot_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
