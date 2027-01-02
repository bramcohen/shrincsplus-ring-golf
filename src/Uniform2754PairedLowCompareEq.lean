import Uniform2754PairedLowCompare
import Uniform2754PairedLowJoinedEq
import Alias29FieldOps
namespace Alias29.PairLite.Tape.P1
open FastRows Finset Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
section
def Dominates (u b k d : ℕ) (i : Bool) (U : ℕ → ℕ) :=
  ∀ e, e≤d → ∀ j, j<nr k d → weights registered u b k d false i e j ≤ U j

theorem feeMono (u b k d : ℕ) (i : Bool) {U : ℕ → ℕ}
    (h : Dominates u b k d i U) (G : Gain) (e : ℕ) (he : e≤d) :
    slabPay registered u b k d false i G e ≤ roundUp
      (dot (stride k d) 1 (nr k d) (fun _ => U) (flat G) 0) (unit b (k+d)) := by
  rw [slabPayEq registered registered_ok,paid,contracted,
    dotEq _ _ _ _ _ _ (show e<groups false d from Nat.lt_succ_of_le he),
    dotEq _ _ _ _ _ _ (by decide)]
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  exact sum_le_sum fun j hj => Nat.mul_le_mul_right _ (h e he j (mem_range.mp hj))

theorem peakBound {F : ℕ → ℕ} {d a : ℕ} (h : ∀ e, e≤d → F e≤a) :
    peak F d ≤ a := by
  induction d with
  | zero => exact h 0 le_rfl
  | succ d ih => rw [peak];exact max_le (h _ le_rfl) (ih fun e he => h e (by omega))

theorem chargeBound (u b k d f : ℕ) (B : Rates) {U : ℕ → ℕ}
    (h : Dominates u b k d (decide (f=2)) U) :
    tailCost registered u b B f k d ≤ roundUp
      (dot (stride k d) 1 (nr k d) (fun _ => U)
        (flat (gain B true (if f=2 then 1 else f) (k+d) 0 0)) 0) (unit b (k+d)) := by
  rw [sharedGain]
  exact peakBound fun e he => feeMono u b k d _ h _ e he

theorem packedBound (u b k d f : ℕ) (B : Rates) {U : ℕ → ℕ} {A P : ℕ}
    (h : Dominates u b k d (decide (f=2)) U)
    (a : acc U (nr k d) = A) (p : rows (stride k d) (nr k d) (fun _ => U) 1 = P)
    (cap : A * acc (flat (gain B true (if f=2 then 1 else f) (k+d) 0 0)) (nr k d) < 2^(stride k d)) :
    tailCost registered u b B f k d ≤ roundUp
      (field (stride k d) (P * forward (stride k d) (flat (gain B true
        (if f=2 then 1 else f) (k+d) 0 0)) (nr k d)) (nr k d - 1)) (unit b (k+d)) := by
  have t := chargeBound u b k d f B h
  have e : sumRows 1 (nr k d) (fun _ => U) = A := by simp only [sumRows,acc,zero_add,a]
  rw [dot,e,if_pos cap,vec,p,Nat.mul_zero,zero_add] at t
  exact t
#print axioms packedBound
end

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
