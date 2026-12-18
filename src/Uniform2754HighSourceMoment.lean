import Alias29ContactsPairPermute

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- Ordered distinct markers, of which h are chosen from the centered cohort.
    A marked center carries twice the unmarked weight. -/
def markerRow (q c j : ℕ) : ℕ :=
  ∑ h ∈ range (j+1),
    j.choose h * c.descFactorial h * (q-c).descFactorial (j-h) * 2^h

def splitMoment (q j U V : ℕ) : ℕ :=
  ∑ c ∈ range (q+1), q.choose c * U^c * V^(q-c) * markerRow q c j

theorem markedTerm (q c j h U V : ℕ) (_hc : c≤q) (_hj : h≤j) :
    q.choose c * U^c * V^(q-c) *
      (j.choose h * c.descFactorial h * (q-c).descFactorial (j-h) * 2^h) =
    (2*U)^h * V^(j-h) * j.choose h *
      (q.choose c * (c.descFactorial h * (q-c).descFactorial (j-h)) *
        U^(c-h) * V^(q-c-(j-h))) := by
  by_cases a : h≤c
  · by_cases b : j-h≤q-c
    · rw [mul_pow]
      have eu : U^h * U^(c-h) = U^c := by rw [←pow_add,Nat.add_sub_of_le a]
      have ev : V^(j-h) * V^(q-c-(j-h)) = V^(q-c) := by rw [←pow_add,Nat.add_sub_of_le b]
      conv_lhs => rw [←eu,←ev]
      ring
    simp [Nat.descFactorial_of_lt (not_le.mp b)]
  simp [Nat.descFactorial_of_lt (not_le.mp a)]

/-- The centered-count mixture is evaluated in constant many powers per digit,
    with no division or rounding inside the sum. -/
theorem splitMomentEq (q j U V : ℕ) :
    splitMoment q j U V = q.descFactorial j * (U+V)^(q-j) * (2*U+V)^j := by
  unfold splitMoment markerRow
  simp only [mul_sum]
  rw [sum_comm,add_pow (2*U) V j,mul_sum]
  apply sum_congr rfl
  intro h hh
  have hj := Nat.lt_succ_iff.mp (mem_range.mp hh)
  have e := Paired.mergePowers q h (j-h) U V
  rw [Nat.add_sub_of_le hj] at e
  rw [←e,mul_comm, mul_sum]
  apply sum_congr rfl
  intro c cc
  exact markedTerm q c j h U V (Nat.lt_succ_iff.mp (mem_range.mp cc)) hj

def priorCount (w : ℕ → ℕ) (i : ℕ) := ∑ d ∈ range i, w d
def initialNumerator (w : ℕ → ℕ) (m u q j : ℕ) :=
  ∑ i ∈ range m, w i * splitMoment q j (priorCount w i) ((u-1)*(2*priorCount w m))
def initialClosed (w : ℕ → ℕ) (m u q j : ℕ) :=
  let v := (u-1)*(2*priorCount w m)
  q.descFactorial j * ∑ i ∈ range m, w i *
    (priorCount w i+v)^(q-j) * (2*priorCount w i+v)^j

theorem initialEq (w : ℕ → ℕ) (m u q j : ℕ) :
    initialNumerator w m u q j = initialClosed w m u q j := by
  simp only [initialNumerator,initialClosed,splitMomentEq,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

def initialRate (w : ℕ → ℕ) (m u q j : ℕ) (g : ℚ) :=
  (initialClosed w m u q j : ℚ) / (priorCount w m * (2 * (u:ℚ) * priorCount w m)^q) * (g/2048)^j

def topHist : ℕ → ℕ
  | 0 => 87
  | 1 => 49
  | 2 => 35
  | 3 => 25
  | 4 => 18
  | 5 => 15
  | 6 => 14
  | 7 => 12
  | _ => 0

theorem topTotal : priorCount topHist 8 = 255 := by decide +kernel
theorem initialZero (m u q : ℕ) (w : ℕ → ℕ) :
    initialNumerator w m u q 0 =
      ∑ i ∈ range m, w i * (priorCount w i+(u-1)*(2*priorCount w m))^q := by
  simp [initialEq,initialClosed]
#print axioms initialEq
#print axioms topTotal
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
