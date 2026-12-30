import Uniform2752InteriorBandTableEval
import Uniform2752InteriorBandLaneTables
import Uniform2752InteriorBandLagRows

/-! Reading the explicit band tables. See InteriorTransportReuse2752. -/
namespace Uniform2752InteriorBandRates.Cache
open Uniform2752InteriorBandTransport Uniform2752InteriorBandTransportCheck
open Uniform2752InteriorBandLane
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {I : Inputs} {s : Nat} (v : Donors) (b f : Nat)

private theorem zeros (rs : Donors) (n : Nat) : maxdot rs (List.replicate n 0) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxdot_iff]
  intro r hr
  clear hr rs
  induction n generalizing r with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases r with
    | nil => simp [List.replicate_succ,dot]
    | cons u r => simpa [List.replicate_succ,dot] using ih r

theorem take_eq (t : Nat) (ht : t < 36) :
    take v b f t = if enabled b f (t/4) then v.getD t zero10 else zero10 := by
  unfold take enabled
  rw [if_neg (by omega)]
  dsimp only
  split <;> rfl

private theorem flat {l : List Nat} {p q : Nat → List Nat}
    (h : ∀ i ∈ l, p i = q i) : l.flatMap p = l.flatMap q := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons,List.flatMap_cons,h.1,ih h.2]

theorem four_eq (hs : s < 46) :
    jointPrices false (incoming v s b f false) =
      four v s (enabled b f ((s-10)/4)) (enabled b f ((s-10)/4-1)) := by
  simp only [jointPrices,Bool.false_eq_true,if_false,List.nil_append,four]
  apply flat
  intro i hi
  have lt := List.mem_range.mp hi
  rw [incoming_at _ _ _ _ _ _ (by omega),lag,source]
  by_cases e : s < 10+i
  · simp [e]
  rw [if_neg e,if_neg e,take_eq v b f _ (by omega)]
  unfold pick
  by_cases h : (s-(10+i))/4 = (s-10)/4
  · rw [if_pos h,h]
  · rw [if_neg h,show (s-(10+i))/4 = (s-10)/4-1 by omega]

theorem short_eq (hn : I.tables false = FN) (lo : 10 ≤ s) (hs : s < 46) :
    short (bandTables I v) s b f =
      maxdot FN.joint (jointPrices false (incoming v s b f false)) := by
  have p : (bandTables I v).1.getD (s-10) (0,0,0) = triple I v s := by
    unfold bandTables
    dsimp only
    rw [lookup_range _ _ (by omega),Nat.add_sub_of_le lo]
  rw [four_eq v b f hs]
  simp only [short,p,triple,hn,show FN.joint = JN from rfl,run_eq validN]
  cases a : enabled b f ((s-10)/4) <;> cases c : enabled b f ((s-10)/4-1)
  · simp only [Bool.false_eq_true,if_false]
    have z : four v s false false = List.replicate 32 0 := by
      simp only [four,pick,ite_self,Bool.false_eq_true,if_false]
      rfl
    rw [z,zeros]
  all_goals rfl

theorem long_eq (hn : I.tables false = FN) (hs : s < 46) (k : Nat) (hk : k < 6) :
    long (bandTables I v) s b f k =
      maxdot (FN.lags.getD k []) (sel ((incoming v s b f false).getD (5+k) [])) := by
  rw [show 5+k = (4+k)+1 by omega,incoming_at _ _ _ _ _ _ (by omega),
    show 10+(4+k) = 14+k by omega,lag]
  have z : maxdot (FN.lags.getD k []) (sel zero10) = 0 := zeros _ 8
  unfold long
  dsimp only
  by_cases e : s < 14+k
  · rw [if_pos (.inl e),if_pos e,z]
  have ht : s-(14+k) < 36 := by omega
  rw [if_neg (by omega),if_neg e,take_eq v b f _ ht]
  split
  · unfold bandTables
    dsimp only
    rw [lookup_range _ _ ht,six,lookup_range _ _ hk,hn]
    exact late_eq _ _
  · exact z.symm

theorem charge_eq (hn : I.tables false = FN) (lo : 10 ≤ s) (hs : s < 46) :
    charge (bandTables I v) v s b f = fast FN false (incoming v s b f false) := by
  have e : early false (incoming v s b f false) =
      (take v b f (s-10)).getD 0 0 + 3*(take v b f (s-10)).getD 1 0 +
        (if s < 11 then zero10 else take v b f (s-11)).getD 1 0 := by
    simp only [early,Bool.false_eq_true,if_false,zero_add]
    rw [incoming_at _ _ _ _ _ 0 (by decide),incoming_at _ _ _ _ _ 1 (by decide)]
    simp only [lag,Nat.add_zero,show 10+1 = 11 from rfl,if_neg (Nat.not_lt.mpr lo)]
  simp only [charge,fast,e,short_eq v b f hn lo hs]
  congr 1
  refine foldl_congr_mem _ _ _ ?_ _
  intro k hk x
  rw [long_eq v b f hn hs k (List.mem_range.mp hk)]

#print axioms short_eq
#print axioms long_eq
#print axioms charge_eq
end Uniform2752InteriorBandRates.Cache
