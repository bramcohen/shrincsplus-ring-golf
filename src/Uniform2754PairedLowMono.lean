import Uniform2754PairedLowSelectEq
namespace Alias29.PairLite.Tape.P1
open FastRows Finset Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {A B : Rates}

abbrev Below (A B : Rates) := ∀ w f k x y z, A w f k x y z ≤ B w f k x y z

theorem keepMono (K : PickRow) (h : Below A B) :
    Below (directOrWide K A) (directOrWide K B) := by
  intro w f k x y z
  unfold directOrWide
  split <;> exact h ..

theorem guardMono (h : Below A B) (w : Bool) (f k x y z : ℕ) :
    guarded A w f k x y z ≤ guarded B w f k x y z := by
  cases w <;> simp only [guarded,Bool.false_eq_true,if_true,if_false] <;>
    split <;> first | exact max_le_max (h ..) (h ..) | exact h ..

theorem roundMono {x y : ℕ} (h : x≤y) (r : ℕ) : roundUp x r ≤ roundUp y r := by
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h r) 1)

theorem chargeMono (h : Below A B) (u b : ℕ) (w t : Bool) (f k x y d e : ℕ) (he : e<groups w d) :
    charge registered u b A w t f k x y d e ≤ charge registered u b B w t f k x y d e := by
  simp only [charge,slabPayEq registered registered_ok,paid,contracted,dotEq _ _ _ _ _ _ he]
  apply roundMono
  apply sum_le_sum
  intro j _
  apply Nat.mul_le_mul_left
  exact guardMono h _ _ _ _ _ _

theorem peakMono {P Q : ℕ → ℕ} (d : ℕ) (h : ∀ e, e≤d → P e ≤ Q e) :
    peak P d ≤ peak Q d := by
  induction d with
  | zero => exact h 0 le_rfl
  | succ d ih => rw [peak,peak];exact max_le_max (h _ le_rfl) (ih fun e he => h e (by omega))

theorem bottomMono {P Q : ℕ → ℕ} (r n : ℕ) (h : ∀ d, d≤n → P d ≤ Q d) :
    bottom r P n ≤ bottom r Q n := by
  simp only [bottom,seriesAcc]
  apply roundMono
  exact sum_le_sum fun d hd => Nat.mul_le_mul_right _ (h d (Nat.lt_succ_iff.mp (mem_range.mp hd)))

theorem stepMono (h : Below A B) (u b q D : ℕ) :
    Below (step registered u b q D A) (step registered u b q D B) := by
  intro w f k x y z
  unfold step
  split
  · unfold broad
    apply bottomMono
    intro d _
    exact Nat.mul_le_mul_left _ (chargeMono h _ _ _ _ _ _ _ _ _ _ (Nat.zero_lt_succ 0))
  unfold price
  apply bottomMono
  intro d _
  split
  · simp only [seriesAcc]
    exact sum_le_sum fun e he => Nat.mul_le_mul_left _ (chargeMono h _ _ _ _ _ _ _ _ _ _ (mem_range.mp he))
  exact Nat.mul_le_mul_left _ (peakMono d fun e he => chargeMono h _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_of_le he))

theorem startMono (h : Below A B) (u q : ℕ) :
    start u q false A ≤ start u q false B := by
  simp only [start,seriesAcc]
  exact sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (guardMono h _ _ _ _ _ _))
#print axioms stepMono
end Alias29.PairLite.Tape.P1
