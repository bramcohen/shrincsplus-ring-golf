import Uniform2754ChainRadiusProofJointShiftRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000



section
theorem noOrientation (d : Mask) (h : (0:Fin 4) ∉ d) :
    ∑ x : Masks.Mask, orientInt d x = 0 := by
  let f : Fin 4 → Bool → ℤ := fun i x =>
    if i ∈ d then if x then 1 else 0 else if x then -1 else 1
  have eq : (∏ i, ∑ x, f i x) = ∑ x : Masks.Mask, orientInt d x := by
    rw [Fintype.prod_sum]
    rfl
  rw [←eq]
  exact prod_eq_zero (mem_univ 0) (by simp [f,h])

theorem emptyFees (m : Mask) (h : m.Nonempty) : fees (fun _ => 0) m = 0 := by
  have hs := demandSum m
  have hp : 0 < m.card := card_pos.mpr h
  obtain ⟨i,hi⟩ : ∃ i, 0 < demand (hue (m:=m)) i := by
    by_cases p : 0 < demand (hue (m:=m)) true
    · exact ⟨true,p⟩
    exact ⟨false,by omega⟩
  exact prod_eq_zero (mem_univ i) (Nat.descFactorial_eq_zero_iff_lt.mpr hi)

theorem emptyCode (u b : ℕ) (v : Bool) (d : Mask) (R : ℕ) :
    integralCode u b 0 (fun _ => 0) (needMask false d) v d R = 0 := by
  by_cases h : (needMask false d).Nonempty
  · simp [integralCode,codeTerm,emptyFees _ h]
  have hn : (0:Fin 4) ∉ d := by
    intro hd
    apply h
    exact ⟨1,mem_filter.mpr ⟨mem_univ _,by change (0:Fin 4) ∈ d;exact hd⟩⟩
  have he := not_nonempty_iff_eq_empty.mp h
  rw [he]
  unfold integralCode
  refine sum_eq_zero fun y _ => ?_
  simp only [codeTerm,pow_zero,room,Nat.zero_sub,seat,notMem_empty,if_false]
  rw [←sum_mul,noOrientation d hn,zero_mul]

theorem unpackZero (r j : ℕ) : _root_.Alias29.Radix.unpack r 0 j = 0 := by
  induction j with
  | zero => simp [_root_.Alias29.Radix.unpack]
  | succ n ih => simp [_root_.Alias29.Radix.unpack,ih]

theorem emptyTicket (u b : ℕ) (v : Bool) (d : Mask) (j : ℕ) :
    unitCoeff u b 0 (fun _ => 0) (needMask false d) v d j = 0 := by
  simp [unitCoeff,natCode,emptyCode,unpackZero]

#print axioms emptyTicket
end

def blank : Window := ⟨0,0,0,0,0,0,0⟩

theorem noCode (u q e l : ℕ) : RefinedGate.integerBlock blank u 0 q e l = 1 := by
  have e0 : erased blank = blank := rfl
  simp only [RefinedGate.integerBlock,e0]
  simp [blank,Reentry.num,blockProduct,palette]

theorem firstCap (u q r : ℕ) :
    _root_.Alias29.Radix.unpack (RefinedGate.capBase blank u 0 q)
      (RefinedGate.capCode blank u 0 q) (r+1) = 0 := by
  simp only [RefinedGate.capCode,RefinedGate.capBase,noCode]
  rw [_root_.Alias29.Radix.unpack]
  exact unpackZero 2 r

theorem emptyAdvance (u q : ℕ) (F : Kernel) :
    advanceFee u 0 q blank false false F = 0 := by
  unfold advanceFee
  apply sum_eq_zero
  intro j _
  cases j with
  | zero =>
    have h (v : Bool) (d : Mask) (i : ℕ) :
        unitCoeff u 0 blank.k (fun _ => 0) (needMask false d) v d i = 0 :=
      emptyTicket _ _ _ _ _
    simp [sharedAmount,endAmount,h,portion]
  | succ j => simp [firstCap]
#print axioms emptyAdvance
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
