import Uniform2754PairedHighPrice
namespace Alias29.PairLite.Tape
open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
theorem emptyMass (u n E L : ℕ) : localMass u 0 n 0 0 E L = 1 := by
  simp [localMass,palette,tag,size,num]

theorem exactRound (a d : ℕ) (hd : 0 < d) : roundUp (a*d) d = a := by
  unfold roundUp
  rw [show a*d+d-1 = d-1 + d*a by rw [mul_comm d]; omega,
    Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (show d-1 < d by omega),zero_add]

theorem firstPrice (A : Cells) (u q D : ℕ) (B : Rates) (f k : ℕ) (hu : 1 < u) (hD : 0 < D) :
    price A u 0 q D B f k 0 0 0 = charge A u 0 B false false f k 0 0 0 0 := by
  have hp : 0 < den u 0 := by
    simp [den]; omega
  have fc : ∀ n d, d ≠ 0 → 1 / 2^(D*d+n) = (0:ℕ) := by
    intro n d hd
    have : 0 < D*d := Nat.mul_pos hD (by omega)
    exact Nat.div_eq_of_lt (one_lt_pow₀ (by decide) (by omega))
  simp only [price,emptyMass,bottom,seriesAcc]
  rw [sum_eq_single 0]
  · simp only [hD,if_true,Nat.mul_zero,pow_zero,Nat.div_one,Nat.sub_zero]
    have c : ∀ n, clipped n 0 0 = 0 := by simp [clipped,size,code]
    simp [c,exactRound _ _ (pow_pos hp _)]
  · intro d _ hd
    split
    · simp [fc _ _ hd]
    · have he : (1:ℕ)/2^d=0 := Nat.div_eq_of_lt (one_lt_pow₀ (by decide) hd)
      simp [he]
  · simp
#print axioms firstPrice
end Alias29.PairLite.Tape

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

def initial (u q : ℕ) (xs : List ℕ) : ℕ :=
  _root_.Alias29.FastRows.acc (fun n => _root_.Alias29.PairLite.choose q n * ((u-1)^(q-n) * xs.getD n 0)) (q+1)

def after (k : Fin 3) (q : ℕ) :=
  Tape.bill registered (Event.width k) q (JoinedPrices.burst q) 1

def Covers (k : Fin 3) (q : ℕ) (xs : List ℕ) : Prop :=
  ∀ n, n ≤ q → ∀ f, f ≤ 1 →
    Tape.charge registered (Event.width k) 0 (after k q) false false f n 0 0 0 0 ≤ xs.getD n 0

theorem initialLe {u q D : ℕ} {A : _root_.Alias29.PairLite.Cells} {B : Tape.Rates} {xs : List ℕ}
    (hu : 1 < u) (hD : 0 < D) (h : ∀ n, n ≤ q → ∀ f, f ≤ 1 →
      Tape.charge A u 0 B false false f n 0 0 0 0 ≤ xs.getD n 0) :
    Tape.start u q true (Tape.step A u 0 q D B) ≤ initial u q xs := by
  simp only [Tape.start,initial,seriesAcc]
  apply sum_le_sum
  intro n hn
  have e := h n (Nat.lt_succ_iff.mp (mem_range.mp hn))
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  simp only [Tape.guarded,Tape.flag,Tape.step,Bool.false_eq_true,if_false,if_true,
    Tape.firstPrice _ _ _ _ _ _ _ hu hD]
  exact max_le (e 0 (by decide)) (e 1 (by decide))

theorem viaFirst {k : Fin 3} {q a : ℕ} {xs : List ℕ} (h : Covers k q xs)
    (bound : initial (Event.width k) q xs ≤ a * (Event.width k)^q) :
    HighRow.Upper k q a := by
  have hu : 1 < Event.width k := by
    have v := widthOK k
    rcases v with v|v|v <;> omega
  have hD : 0 < JoinedPrices.burst q := by unfold JoinedPrices.burst; omega
  apply HighRow.byTape k (JoinedPrices.burst q)
  rw [Tape.result,peel _ _ _ _ 0 (by decide)]
  exact (initialLe hu hD h).trans bound
#print axioms viaFirst
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
