import Alias29ContactsGuardOnly
namespace Alias29.Header.Price.Tail2754
open Short2755 Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Short2755.Primary.RootGame.CountCert Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

open Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Short2755.Primary.RootGame.Alias29.FastPairs

def top (q : ℕ) :=
  (q.choose 1*2320*D^3 + q.choose 2*398525632*D^2 +
    q.choose 3*13860051953680*D)*798 + q.choose 4*1020^5*7^4*86
def bot := 1020*D^4*1000

theorem four (i : ℕ) (hi : 3 < i) : mixPrice i ≤ (86/1000:ℚ)*(i.choose 4:ℚ) := by
  rcases show i=4 ∨ i=5 ∨ 6 ≤ i by omega with rfl|rfl|h
  · have e : evaluate (totalPower 4) 165 = 227351251230290848 := by decide +kernel
    rw [mixFormula,e]
    decide +kernel
  · have e : evaluate (totalPower 5) 165 = 2737979661348290060560 := by decide +kernel
    rw [mixFormula,e]
    decide +kernel
  refine (mixRange i).2.trans ?_
  have u : ((6:ℕ).choose 4:ℚ) ≤ i.choose 4 := Nat.cast_le.mpr (Nat.choose_le_choose 4 h)
  exact le_trans (by decide +kernel : (1:ℚ) ≤ 86/1000*((6:ℕ).choose 4:ℚ))
    (mul_le_mul_of_nonneg_left u (by norm_num))

theorem bound (q : ℕ) (hq : 69 ≤ q) (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (h4 : ∀ i, 3 < i → f i ≤ (86/1000:ℚ)*(i.choose 4:ℚ))
    (h0 : f 0 = 0) (h1 : f 1 = 2320/7282800) (h2 : f 2 = 398525632/51999192000)
    (h3 : f 3 = 13860051953680/371274230880000) :
    (∑ i ∈ range (q+1), active^i*(1-active)^(q-i)*(q.choose i:ℚ)*f i)
      ≤ top q / (bot:ℚ) := by
  let g := fun j => if j ≤ 3 then f j else 0
  have cut (i : ℕ) (hi : 3 < i) : g i = 0 := if_neg (not_le.mpr hi)
  have hp : 0 ≤ active := by decide +kernel
  have hr : 0 ≤ 1-active := by decide +kernel
  have h (n i : ℕ) : Distinct.single active f n i ≤
      Distinct.single active (fun j => g j + (86/1000:ℚ)*(j.choose 4:ℚ)) n i := by
    induction n generalizing i with
    | zero =>
      rw [Distinct.single,Distinct.single]
      by_cases hi : i ≤ 3
      · rw [show g i = f i from if_pos hi]
        exact le_add_of_nonneg_right (by positivity)
      · rw [cut i (by omega),zero_add]
        exact h4 i (by omega)
    | succ n ih =>
      rw [Distinct.single,Distinct.single]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hr) (mul_le_mul_of_nonneg_left (ih _) hp)
  rw [exactSum]
  refine (h q 0).trans ?_
  rw [linear,chooseMoment,finiteSingle _ _ 3 cut]
  have he : ∀ i ∈ range (3+1), prob q active i * g (0+i) ≤
      (q.choose i : ℚ)*active^i * (798/1000) * f i := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [zero_add,show g i = f i from if_pos (by omega),prob]
    apply mul_le_mul_of_nonneg_right _ (hf i).1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_of_le_one hr (by linarith) (show 66 ≤ q-i by omega)).trans
      (by decide +kernel)
  refine (add_le_add (sum_le_sum he) le_rfl).trans_eq ?_
  simp only [sum_range_succ,sum_range_zero,h0,h1,h2,h3,top,bot,D,active,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

open Short2755.Primary.RootGame.Alias29
theorem suffixBound {q : ℕ} (hq : 69 ≤ q) (z : Site) (x : Fin q → ℕ) :
    chargeSuffix z x ≤ top q/(bot:ℚ) := by
  have h := (physicalPacked z (fun i => suffix (x i))
    (fun _ => 1/2048) (fun _ => 1/2048) (fun i => suffix_ok z _)).1
  rw [mixBinomial,Fintype.card_fin,show (7:ℚ)*(1/2048) = active by decide +kernel] at h
  exact h.trans (bound q hq mixPrice mixRange four mixZero mixOne mixTwo mixThree)

#print axioms suffixBound
end
end Alias29.Header.Price.Tail2754

-- rss41003
