import Uniform2754PairedLowCompare
import Uniform2754PairedLowUpperProof
import Alias29FieldOps
namespace Alias29.PairLite.Tape.P1
open FastRows Finset Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem readAnd (s x y j : ℕ) :
    Radix.unpack (2^s) (x &&& y) j =
    (Radix.unpack (2^s) x j &&& Radix.unpack (2^s) y j) := by
  simp only [Radix.field,←pow_mul,←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem dominatesPacked {s n P : ℕ} (hs : 1 ≤ s) (F : ℕ → ℕ)
    (h : (∑ j ∈ range n,F j)<2^(s-1))
    (t : Radix.encode (2^s) n F ≤ P)
    (m : ((P-Radix.encode (2^s) n F) &&& ribbon s n) = P-Radix.encode (2^s) n F)
    (j : ℕ) (hj : j<n) : F j ≤ field s P j := by
  let z := Radix.encode (2^s) n F
  have split : 2^s=2^(s-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel hs]
  have one : 0 < 2^s := by positivity
  have low (r : ℕ) (hr : r<n) : F r < 2^(s-1) :=
    lt_of_le_of_lt (single_le_sum (f:=F) (fun _ _ => Nat.zero_le _) (mem_range.mpr hr)) h
  have w (r : ℕ) (hr : r<n) : Radix.unpack (2^s) z r = F r :=
    Radix.extract _ one n F (fun i hi => by have := low i hi;omega) r hr
  have small (r : ℕ) (hr : r<n) : Radix.unpack (2^s) (P-z) r ≤ 2^(s-1)-1 := by
    have d : Radix.unpack (2^s) ((P-z) &&& ribbon s n) r = Radix.unpack (2^s) (P-z) r := congrArg (fun a => Radix.unpack (2^s) a r) m
    rw [readAnd,ribbon,leftAcc] at d
    have e := Radix.extract (2^s) one n (fun _ => 2^(s-1)-1) (fun _ _ => by omega) r hr
    unfold Radix.encode at e
    rw [e] at d
    exact d ▸ Nat.and_le_right
  have a : ∀ r ≤ j, Radix.unpack (2^s) z r + Radix.unpack (2^s) (P-z) r < 2^s := by
    intro r hr
    have b := lt_of_le_of_lt hr hj
    rw [w r b]
    have := small r b
    have := low r b
    omega
  have x := Radix.addAt (2^s) z (P-z) j a
  rw [Nat.add_sub_of_le t,w j hj] at x
  rw [field,Nat.shiftRight_eq_div_pow,pow_mul,←Radix.field,x]
  omega

theorem matrixProof (u b k d : ℕ) (i : Bool) (A P : ℕ)
    (h : coversMatrix u b k d i A P = true) :
    (acc (field (stride k d) P) (nr k d)=A ∧
      rows (stride k d) (nr k d) (fun _ => field (stride k d) P) 1=P) ∧
      Dominates u b k d i (field (stride k d) P) := by
  simp only [coversMatrix,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  refine ⟨h.1,?_⟩
  intro e he j hj
  have q := h.2 e (Nat.lt_succ_of_le he)
  rw [keyEq registered registered_ok _ _ _ _ _ _ _ _ he,keyEq registered registered_ok _ _ _ _ _ _ _ _ he] at q
  simp only [one_pow,mul_one] at q
  exact dominatesPacked (s:=stride k d) (n:=nr k d) (by unfold stride;omega) _ q.1 q.2.1 q.2.2 j hj
#print axioms matrixProof
end Alias29.PairLite.Tape.P1
