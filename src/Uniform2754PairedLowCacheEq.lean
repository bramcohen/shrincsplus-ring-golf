import Uniform2754PairedLowCache
import Uniform2754PairedLowSparseEq
namespace Alias29.PairLite.Tape.P1
open FastRows
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

theorem lookupEq {B : Rates} {C : Columns} (h : test B C 0 9 = true) :
    lookup C B = B := by
  funext w f k x y z
  unfold lookup
  split
  · rename_i p
    rcases p with ⟨rfl,hf,hk,hx,hy,hz⟩
    change (if digit (C x y z) f k = 0 then _ else _) = _
    split
    · rfl
    rename_i hn
    have hn' : C x y z ≠ 0 := fun e => hn (by simp [e,digit])
    have a := List.all_eq_true.mp h x (List.mem_range.mpr hx)
    simp only [zero_add] at a
    have b := List.all_eq_true.mp a y (List.mem_range.mpr hy)
    have c := List.all_eq_true.mp b z (List.mem_range.mpr hz)
    rw [if_neg hn'] at c
    have d := List.all_eq_true.mp c k (List.mem_range.mpr hk)
    have t := List.all_eq_true.mp d f (List.mem_range.mpr hf)
    simp only [if_neg hn,decide_eq_true_eq] at t
    exact t.symm
  rfl

theorem restartEq (u q D m n : ℕ) :
    restart u q D m (sparseRoll registered u q D m) n = sparseRoll registered u q D (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [restart,ih,Nat.add_succ,sparseRoll]

theorem sameStep (u b q D : ℕ) (B : Rates) (hb : 5 ≤ b) :
    step registered u b q D B = step registered 16 b q D B := by
  have s : starts u b = starts 16 b := by
    simp only [starts,if_neg (show b ≠ 0 by omega),if_neg (show b ≠ 1 by omega)]
  have p : profile u b = profile 16 b := by
    simp only [profile,if_neg (show b ≠ 0 by omega),if_neg (show b ≠ 1 by omega)]
  have ke (k d e : ℕ) (w i : Bool) :
      kernel registered u b k d e w i = kernel registered 16 b k d e w i := by
    funext o t a
    simp only [kernel,PairLite.broad,blockPoly,basis,narrow,s,p]
  have ch (w j : Bool) (f k x y d : ℕ) :
      charge registered u b B w j f k x y d = charge registered 16 b B w j f k x y d := by
    funext e
    simp only [charge,slabPay,slabCost,capital,slab,key,fullEntry,weights,ke,s]
  funext w f k x y z
  simp only [step,broad,price,tailCost,ch,localMass,num,den,
    if_neg (show b ≠ 0 by omega),if_neg (show ¬ b ≤ 2 by omega),
    if_neg (show b ≠ 3 by omega),if_neg (show b ≠ 4 by omega)]

theorem sameSuffix (u q D m : ℕ) (hm : m ≤ 6) :
    sparseRoll registered u q D m = sparseRoll registered 16 q D m := by
  rw [sparseRollEq,sparseRollEq]
  induction m with
  | zero => rfl
  | succ m ih => rw [roll,roll,ih (by omega),sameStep u _ _ _ _ (by omega)]

theorem resume {u q D m n : ℕ} {B : Rates} (h : B = sparseRoll registered 16 q D m)
    (hm : m ≤ 6) (hn : m+n=11) :
    start u q false (restart u q D m B n) = total u q D := by
  rw [h,←sameSuffix u _ _ _ hm,restartEq,hn,total]
#print axioms resume
end Alias29.PairLite.Tape.P1
