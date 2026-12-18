import Alias29ContactsRect
import Alias29ContactsSerial

namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Finset
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem digitSum {a b : Nat} (ha : a ≤ 11) (hb : b ≤ 13) (c : Nat) :
    digit a b c =
      ∑ i : Key, if first i=a ∧ second i=b ∧ third i ≤ c then weight i else 0 := by
  unfold digit
  split
  · rename_i h
    let i : Key := ⟨14*a+b-(if 154 ≤ 14*a+b then 1 else 0), by split <;> omega⟩
    have codei : serial i = 14*a+b := by
      unfold serial i
      simp only
      split_ifs <;> omega
    have ai : first i=a := by rw [first,codei];omega
    have bi : second i=b := by rw [second,codei];omega
    have ci : third i ≤ c := by have := (PhysicalRanks.valid i).2.2;omega
    rw [sum_eq_single i]
    · rw [if_pos (show first i=a ∧ second i=b ∧ third i ≤ c from ⟨ai,bi,ci⟩)]
      exact multiplicityEq i
    · intro j _ ne
      exact if_neg (fun e => ne (unique (e.1.trans ai.symm) (e.2.1.trans bi.symm)))
    · simp
  · rename_i n
    symm
    apply sum_eq_zero
    intro i _
    apply if_neg
    intro e
    have := (PhysicalRanks.valid i).2.2
    omega

def cumulative (a b c : Nat) : Nat :=
  ∑ i : Key, if first i < a ∧ second i < b ∧ third i ≤ c then weight i else 0

theorem stepSum {a b : Nat} (ha : a ≤ 11) (hb : b ≤ 13) (c : Nat) :
    cumulative (a+1) (b+1) c + cumulative a b c =
    cumulative a (b+1) c + cumulative (a+1) b c + digit a b c := by
  rw [digitSum ha hb c]
  unfold cumulative
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : third i ≤ c
  · simp only [h,and_true]
    rcases lt_trichotomy (first i) a with u|u|u <;>
      rcases lt_trichotomy (second i) b with v|v|v <;>
      split_ifs <;> omega
  · simp [h]

theorem boxEq {a b c : Nat} (ha : a ≤ 12) (hb : b ≤ 14) (hc : c ≤ 22) :
    box a b c = cumulative a b c := by
  induction a generalizing b with
  | zero => simp [box,cumulative]
  | succ a iha =>
    induction b with
    | zero => simp [box,cumulative]
    | succ b ihb =>
      have e := equation (a:=a) (b:=b) (c:=c) (by omega) (by omega) hc
      have k := stepSum (a:=a) (b:=b) (by omega) (by omega) c
      rw [iha (by omega) (by omega),iha (by omega) hb,ihb (by omega)] at e
      omega

theorem physicalRect {a b c : Nat} (ha : a ≤ 11) (hb : b ≤ 13) (hc : c ≤ 22) :
    rect a b c = ∑ r : Rank, if first r.1 ≤ a ∧ second r.1 ≤ b ∧ third r.1 ≤ c then 1 else 0 := by
  have e : rect a b c = cumulative (a+1) (b+1) c :=
    boxEq (a:=a+1) (b:=b+1) (by omega) (by omega) hc
  rw [e,cumulative,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp; split <;> simp

#print axioms physicalRect
end Short2755.Primary.RootGame.Alias29.FastPairs
