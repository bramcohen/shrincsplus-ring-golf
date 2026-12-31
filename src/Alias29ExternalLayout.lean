import Alias29ExternalBits
namespace Short2755.Primary.RootGame.Alias29.Event
open Contacts PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Alias29.Header.Price (endpoint volume reads)
noncomputable section
set_option maxHeartbeats 210000
set_option maxRecDepth 8000
open _root_.Alias29.Alphabet (takeLow)
private theorem recover (n j : ℕ) (hj : j < n) (x : Fin (2^n)) (v : ℕ)
    (e : x.val = v%2^n) : (rev n x).val.testBit (n-1-j) = v.testBit j := by
  rw [reverse_bit n _ (by omega),show n-1-(n-1-j)=j by omega,e,Nat.testBit_mod_two_pow,
    decide_eq_true hj,Bool.true_and]
private theorem value (a i : ℕ) : (a.testBit i).toNat = a/2^i%2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases e : a / 2^i % 2 = 1
  · simp [e]
  · have h : a/2^i%2=0 := by omega
    simp [h]
private theorem r1 (d : Fin (2^46)) : (routeBits d).1 = rev 17 (takeLow (2^17) (2^29) d).1 := rfl
private theorem r2 (d : Fin (2^46)) : (routeBits d).2.1 =
    rev 27 (takeLow (2^27) 4 (takeLow (2^17) (2^29) d).2).1 := rfl
theorem first_bit (k : Fin 3) (x : Ticket) (j : ℕ) (hj : j ≤ 16) :
    (turn x j).toNat = (pack k x).1.val/2^(16-j)%2 := by
  rw [← value]
  have v : (pack k x).1.val%2^17 = (routeBits x.1.2).1.val := by
    rw [pack_fst]
    change ((routeBits x.1.2).1.val + 2^17*(rootBits k x.1.1).1.val)%2^17 = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (routeBits x.1.2).1.isLt]
  have r : (routeBits x.1.2).1.val.testBit (16-j) = x.1.2.val.testBit j := by
    rewrite [r1]
    have t := recover 17 j (by omega) ((takeLow (2^17) (2^29) x.1.2).1) x.1.2.val rfl
    norm_num only [Nat.reduceSub] at t
    exact t
  have e := congrArg (fun y : ℕ => y.testBit (16-j)) v
  simp only [Nat.testBit_mod_two_pow,show 16-j < 17 by omega,decide_true,Bool.true_and,r] at e
  rw [e,turn,Nat.testBit_eq_decide_div_mod_eq]

theorem next_bit (k : Fin 3) (x : Ticket) (j : ℕ) (hj : j < 27) :
    (turn x (17+j)).toNat = (pack k x).2.1.1.val/2^(26-j)%2 := by
  rw [←value,pack_more]
  have r : (routeBits x.1.2).2.1.val.testBit (26-j) = (x.1.2.val/2^17).testBit j := by
    rewrite [r2]
    have t := recover 27 j hj ((takeLow (2^27) 4 (takeLow (2^17) (2^29) x.1.2).2).1) (x.1.2.val/2^17) rfl
    norm_num only [Nat.reduceSub] at t
    exact t
  dsimp only
  rw [r,←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,turn,Nat.testBit_eq_decide_div_mod_eq]

private theorem toB (x : Fin 2) : finTwoEquiv x = decide (x.val=1) := by fin_cases x <;> decide
theorem guard_bits (k : Fin 3) (x : Ticket) :
    (pack k x).2.1.2.1 = turn x 44 ∧ (pack k x).2.1.2.2.1 = turn x 45 := by
  rw [pack_more]
  let z := (takeLow (2^27) 4 (takeLow (2^17) (2^29) x.1.2).2).2
  change finTwoEquiv (takeLow 2 2 z).1 = turn x 44 ∧ finTwoEquiv (takeLow 2 2 z).2 = turn x 45
  rw [toB,toB]
  change decide (x.1.2.val/2^17/2^27%2=1) = _ ∧ decide (x.1.2.val/2^17/2^27/2=1) = _
  unfold turn
  have h := x.1.2.isLt
  norm_num
  constructor <;> omega

variable {q : ℕ} (k : Fin 3) (xs : Fin q → Ticket)
theorem read_pack : reads (tapes k xs) (fun i => (pack k (xs i)).1) :=
  ⟨fun i => (pack_owner k (xs i)).symm,fun i => first_bit k (xs i)⟩
theorem pack_end (x : Ticket) : terminal k x =
    realize (endpoint (pack k x).1.val (pack k x).2.1.1) (pack k x).2.1.2 := by
  have h := _root_.Alias29.Header.Price.fresh (read_pack k (fun _ : Fin 1 => x)) 0 _
    (next_bit k x)
  change (path k x).site 44 = endpoint (pack k x).1.val (pack k x).2.1.1 at h
  unfold terminal endAt realize
  rw [h,(guard_bits k x).1,(guard_bits k x).2]
  rfl
#print axioms pack_end
end
end Short2755.Primary.RootGame.Alias29.Event

-- rss41004
