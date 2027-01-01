import HeavyTargetBits2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target
open GuardPower.Exchange

def turnAt (x : Bits 7) (i : ℕ) := reflected x ⟨i%6,by omega⟩

def zeros (x : Bits 7) : ℕ → Bool
  | 0 => true
  | i+1 => zeros x i && !(turnAt x i)

def firstOne (x : Bits 7) (i : ℕ) := zeros x i && turnAt x i

theorem zeros_iff (x : Bits 7) (d : ℕ) :
    zeros x d = true ↔ ∀ i < d, turnAt x i = false := by
  induction d with
  | zero => simp [zeros]
  | succ d ih => simp [zeros,ih,Nat.forall_lt_succ_right]

theorem split_one (x : Bits 7) (d : ℕ) :
    (∑ i ∈ range d, (firstOne x i).toNat) + (zeros x d).toNat = 1 := by
  induction d with
  | zero => simp [zeros]
  | succ i ih =>
    have step : (firstOne x i).toNat + (zeros x (i+1)).toNat = (zeros x i).toNat := by
      rw [firstOne,zeros]
      cases zeros x i <;> cases turnAt x i <;> rfl
    rw [sum_range_succ,Nat.add_assoc,step,ih]

-- See HeavyTargetSplitCost2752.md.
private def flipAt (i : Fin 6) (x : Bits 7) : Bits 7 :=
  fun k => if k.val = i.val + 1 then !(x k) else x k

private theorem flipTwice (i : Fin 6) (x : Bits 7) : flipAt i (flipAt i x) = x := by
  funext k
  by_cases e : k.val = i.val + 1 <;> simp [flipAt,e]

private theorem flipTurn (i : Fin 6) (x : Bits 7) :
    turnAt (flipAt i x) i.val = !(turnAt x i.val) := by
  have sel : (⟨i.val%6,by omega⟩ : Fin 6) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [turnAt,sel,reflected,flipAt,Fin.val_zero,Fin.val_succ,
    if_neg (show 0 ≠ i.val + 1 by omega),if_pos (rfl : i.val + 1 = i.val + 1)]
  cases x 0 <;> simp

private theorem flipZeros (i : Fin 6) (x : Bits 7) :
    zeros (flipAt i x) i.val = zeros x i.val := by
  have keep (j : ℕ) (lt : j < i.val) : turnAt (flipAt i x) j = turnAt x j := by
    have ne : j%6 + 1 ≠ i.val + 1 := by omega
    simp only [turnAt,reflected,flipAt,Fin.val_zero,Fin.val_succ,
      if_neg (show 0 ≠ i.val + 1 by omega),if_neg ne]
  apply Bool.eq_iff_iff.mpr
  rw [zeros_iff,zeros_iff]
  exact ⟨fun h j hj => (keep j hj).symm.trans (h j hj),
    fun h j hj => (keep j hj).trans (h j hj)⟩

private def Zset (d : ℕ) := univ.filter fun x : Bits 7 => zeros x d
private def Fset (d : ℕ) := univ.filter fun x : Bits 7 => firstOne x d

private theorem flipCount (i : Fin 6) : (Fset i.val).card = (Zset (i.val+1)).card := by
  apply card_bij' (fun x _ => flipAt i x) (fun x _ => flipAt i x)
  · intro x hx
    simp only [Zset,mem_filter,mem_univ,true_and,zeros,flipZeros,flipTurn,Bool.not_not]
    exact (mem_filter.mp hx).2
  · intro x hx
    simp only [Fset,mem_filter,mem_univ,true_and,firstOne,flipZeros,flipTurn]
    exact (mem_filter.mp hx).2
  · exact fun x _ => flipTwice i x
  · exact fun x _ => flipTwice i x

private theorem countStep (i : Fin 6) :
    (Zset i.val).card = (Zset (i.val+1)).card * 2 := by
  have splitSet : Zset i.val = Fset i.val ∪ Zset (i.val+1) := by
    ext x
    simp only [Zset,Fset,mem_union,mem_filter,mem_univ,true_and,firstOne,zeros]
    cases turnAt x i.val <;> simp
  have sep : Disjoint (Fset i.val) (Zset (i.val+1)) := by
    apply disjoint_left.mpr
    intro x hf hz
    simp only [Fset,Zset,mem_filter,mem_univ,true_and,firstOne,zeros] at hf hz
    cases h : turnAt x i.val <;> simp [h] at hf hz
  rw [splitSet,card_union_of_disjoint sep,flipCount,Nat.mul_two]

private theorem prefixCount (d : ℕ) (le : d ≤ 6) : (Zset d).card * 2^d = 128 := by
  induction d with
  | zero =>
    have e : Zset 0 = univ := by ext x; simp [Zset,zeros]
    rw [e,card_univ,Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    decide
  | succ d ih =>
    have step : (Zset d).card = (Zset (d+1)).card * 2 := countStep ⟨d,le⟩
    rw [pow_succ',← Nat.mul_assoc,← step]
    exact ih (by omega)

#print axioms flipTwice
#print axioms flipTurn
#print axioms flipZeros
#print axioms flipCount
#print axioms countStep
#print axioms prefixCount

theorem zero_count : ∀ i : Fin 6,
    (univ.filter fun x : Bits 7 => zeros x (i.val+1)).card * 2^(i.val+1) = 128 := by
  exact fun i => prefixCount (i.val+1) i.isLt

theorem first_count : ∀ i : Fin 6,
    (univ.filter fun x : Bits 7 => firstOne x i.val).card * 2^(i.val+1) = 128 := by
  intro i
  change (Fset i.val).card * 2^(i.val+1) = 128
  rw [flipCount]
  exact prefixCount (i.val+1) i.isLt

end Target

#print axioms Target.zeros_iff
#print axioms Target.split_one
#print axioms Target.zero_count
#print axioms Target.first_count
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
