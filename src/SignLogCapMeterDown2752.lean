import SignLogCapMeterJoin2752

namespace Alias29.U2752.Top.Mem.Meter
set_option maxHeartbeats 2600000

section
open Finset Uniform2752.Top
open Alias29.U2752.HT3.Frames (capacity)
def allowance (j : ℕ) := if 412 ≤ j then 645 else joinSteps2 j
def quota (j : ℕ) := if 412 ≤ j then 5 else 2 * capacity j

def budget (n : ℕ) := ∑ j ∈ Ico 2 (n+2), allowance j
def callsAt (n : ℕ) := ∑ j ∈ Ico 2 (n+2), quota j

def joinDebit (c d : ℕ) :=
  (c+(d+d)+1) * (200+4*(d+d)+7*c) + 100 +
    (11 + (8*(d*(d+1)) + (21*c+74)*c) + (8*c+10))

private theorem prices (j : ℕ) (lo : 2 ≤ j) (hi : j < 412) :
    allowance j = joinDebit (row j).target (row j).child ∧
    quota j = 2 * (row j).target := by
  have kids : cap (2*j) = (row j).child ∧ cap (2*j+1) = (row j).child := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (schedule ⟨k,by omega⟩).2.2
  have cj : capAt j = (row j).target := if_pos hi
  unfold allowance quota
  rw [if_neg (by omega),if_neg (by omega)]
  unfold joinSteps2 completeSteps hitB
  rw [capacity_eq lo,capacity_eq (show 2 ≤ 2*j by omega),
    capacity_eq (show 2 ≤ 2*j+1 by omega),cj,
    show cap j = _ from cj,kids.1,kids.2]
  exact ⟨rfl,rfl⟩

private theorem cut (w : ℕ → ℕ → ℕ) (a b c d : ℕ)
    (ha : 2 ≤ a) (hb : a ≤ b) (hi : b ≤ 412)
    (eq : ∀ j, a ≤ j → j < b → (row j).target = c ∧ (row j).child = d) :
    ∑ j ∈ Ico 2 b, w (allowance j) (quota j) =
      (∑ j ∈ Ico 2 a, w (allowance j) (quota j)) + (b-a)*w (joinDebit c d) (2*c) := by
  rw [← sum_Ico_consecutive _ ha hb]
  congr 1
  have same (j : ℕ) (hj : j ∈ Ico a b) :
      w (allowance j) (quota j) = w (joinDebit c d) (2*c) := by
    obtain ⟨l,r⟩ := mem_Ico.mp hj
    obtain ⟨x,y⟩ := prices j (by omega) (by omega)
    obtain ⟨u,v⟩ := eq j l r
    rw [x,y,u,v]
  rw [sum_congr rfl same,sum_const,Nat.card_Ico,smul_eq_mul]

theorem total (w : ℕ → ℕ → ℕ) :
    ∑ j ∈ Ico 2 824, w (allowance j) (quota j) =
      2 * w (joinDebit 7183 1492) (2*7183) +
      4 * w (joinDebit 1492 543) (2*1492) +
      8 * w (joinDebit 543 263) (2*543) +
      16 * w (joinDebit 263 180) (2*263) +
      32 * w (joinDebit 180 144) (2*180) +
      39 * w (joinDebit 144 140) (2*144) +
      25 * w (joinDebit 144 14) (2*144) +
      78 * w (joinDebit 140 13) (2*140) +
      50 * w (joinDebit 14 5) (2*14) +
      156 * w (joinDebit 13 5) (2*13) +
      412 * w 645 5 := by
  have tips (j : ℕ) (hj : j ∈ Ico 412 824) : w (allowance j) (quota j) = w 645 5 := by
    have := (mem_Ico.mp hj).1
    simp [allowance,quota,this]
  rw [← sum_Ico_consecutive _ (show 2 ≤ 412 by decide) (show 412 ≤ 824 by decide),
    sum_congr (s₁ := Ico 412 824) rfl tips,sum_const,Nat.card_Ico,smul_eq_mul]
  rw [cut w 256 412 13 5 (by decide) (by decide) (by decide) (by
    intro j lo hi
    unfold row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
    exact ⟨rfl,rfl⟩)]
  rw [cut w 206 256 14 5 (by decide) (by decide) (by decide) (by
    intro j lo hi
    unfold row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    exact ⟨rfl,rfl⟩)]
  rw [cut w 128 206 140 13 (by decide) (by decide) (by decide) (by
    intro j lo hi
    unfold row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact ⟨rfl,rfl⟩)]
  rw [cut w 103 128 144 14 (by decide) (by decide) (by decide) (by
    intro j lo hi
    unfold row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact ⟨rfl,rfl⟩)]
  rw [cut w 64 103 144 140 (by decide) (by decide) (by decide) (by
    intro j lo hi
    unfold row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact ⟨rfl,rfl⟩)]
  rw [cut w 32 64 180 144 (by decide) (by decide) (by decide) (by
    intro j lo hi
    unfold row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    exact ⟨rfl,rfl⟩)]
  rw [cut w 16 32 263 180 (by decide) (by decide) (by decide) (by
    intro j lo hi
    unfold row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact ⟨rfl,rfl⟩)]
  rw [cut w 8 16 543 263 (by decide) (by decide) (by decide) (by
    intro j lo hi
    unfold row
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact ⟨rfl,rfl⟩)]
  rw [cut w 4 8 1492 543 (by decide) (by decide) (by decide) (by
    intro j lo hi
    unfold row
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact ⟨rfl,rfl⟩)]
  rw [cut w 2 4 7183 1492 (by decide) (by decide) (by decide) (by
    intro j lo hi
    unfold row
    rw [if_neg (by omega), if_pos (by omega)]
    exact ⟨rfl,rfl⟩)]
  simp only [Ico_self,sum_empty,zero_add]

theorem sum_steps : budget 822 = 4192554292 := by
  unfold budget
  rw [total (fun x _ => x)]
  decide

theorem sum_blocks : callsAt 822 = 117080 := by
  unfold callsAt
  rw [total (fun _ y => y)]
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
variable {im : Image} {T : Leaves} {R : ℕ → MachineState → Heap → Prop}

def Charge (b extra : ℕ) (c : ExecCost) : Prop :=
  c.blocks ≤ b ∧ c.cycles ≤ c.steps + 147*c.blocks + extra

theorem Charge.add {b d i j : ℕ} {c e : ExecCost}
    (h : Charge b i c) (k : Charge d j e) : Charge (b+d) (i+j) (c.add e) := by
  unfold Charge at *
  simp only [ExecCost.add]
  omega

theorem descend
    (one : ∀ (j : ℕ) s H, 2 ≤ j → j < 824 → R j s H →
      SimRun im s (batchNode T j H) (allowance j)
        (fun t G c => R (j-1) t G ∧ Charge (quota j) 1935 c))
    {s : MachineState} {H : Heap} (n : ℕ) (hi : n ≤ 822) (v : R (n+1) s H) :
    SimRun im s (batchDown T n H) (budget n)
      (fun t G c => R 1 t G ∧ Charge (callsAt n) (1935*n) c) := by
  induction n generalizing s H with
  | zero =>
    rw [batchDown]
    refine (SimRun.of_steps_val H (Steps.refl (image := im) s)).conseq (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨v,Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    have head := one (n+2) _ _ (by omega) (by omega) v
    have add : budget (n+1) = allowance (n+2) + budget n := by
      unfold budget
      rw [Finset.sum_Ico_succ_top (show 2 ≤ n+2 by omega),Nat.add_comm]
    rw [batchDown,add]
    refine (SimRun.bind head (ideal₂ := batchDown T n)
      (P₂ := fun _ _ _ t G c => R 1 t G ∧ Charge (callsAt n) (1935*n) c)
      (m₂ := budget n) (fun _ _ _ st _ => ih (by omega) st.1)).conseq le_rfl ?_
    rintro _ _ _ ⟨_,_,_,_,⟨_,a⟩,_,⟨result,b⟩,_,rfl⟩ _
    refine ⟨result,?_⟩
    have count : callsAt (n+1) = quota (n+2) + callsAt n := by
      unfold callsAt
      rw [Finset.sum_Ico_succ_top (show 2 ≤ n+2 by omega),Nat.add_comm]
    rw [count,show 1935*(n+1) = 1935 + 1935*n by omega]
    exact a.add b
end

end Alias29.U2752.Top.Mem.Meter
