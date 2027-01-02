import SignUpperScreen
import SignHT0Screened

/-! Equivalence between the three upper callback screens and the
corresponding count predicates on valid, unranked words. -/
namespace Alias29.U2752.Signer.UpperScreen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT0Screen
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1500000

open Uniform2753.CountScreen (Hits)
open Finset

def level : Layer → Nat | .one => 1 | .two => 2 | .three => 3
abbrev row (l : Layer) := Uniform2752.CountScreen.layer (level l)

variable {l : Layer} {w : (row l).Word} {d : Nat → Nat} {p : Nat}

theorem size_eq (l : Layer) : size l = (row l).plain + 9 := by cases l <;> rfl

private def correction (l : Layer) (i : Nat) : Word :=
  if l = .three then
    if (word (size l-i) + 18446744073709551594).ult 1 then 1 else 0
  else 0

/-- The first HT3 digit uses width 42. Its correction increases the
sample by one against the common threshold. -/
private theorem local_width (l : Layer) :
    ∀ i, (row l).widths i + (correction l i.val).toNat = top l + 1 := by
  cases l <;> decide +kernel

private theorem contribution (valid : (row l).Valid w)
    (matchDigits : ∀ i : Fin ((row l).plain+9), d i.val = w i) (i : Fin ((row l).plain + 9)) :
    (if sample l d i.val < top l then 1 else 0) +
      (if w i = (row l).widths i - 1 then 1 else 0) = (1 : Nat) := by
  have hw := local_width l i
  have topBound : top l ≤ 53 := by cases l <;> decide
  have hi := valid.1 i
  have eq : adjusted l (word (d i.val)) (word (size l-i.val)) =
      word (d i.val) + correction l i.val := by
    unfold adjusted correction
    by_cases h : l = .three <;> simp [h]
  rw [sample,eq,matchDigits i,BitVec.toNat_add,nat_word (by omega),Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> omega

private theorem count_sum (l : Layer) (d : Nat → Nat) (n : Nat) :
    countBelow l d n = ∑ i ∈ range n, if sample l d i < top l then 1 else 0 := by
  induction n with
  | zero => simp [countBelow]
  | succ n ih => rw [countBelow, sum_range_succ, ih]

theorem count_eq (valid : (row l).Valid w) (matchDigits : ∀ i : Fin ((row l).plain+9), d i.val = w i) :
    countBelow l d (size l) + Uniform2753.CountScreen.starts (row l).widths w = size l := by
  rw [size_eq,count_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => if sample l d i < top l then (1 : Nat) else 0),
    Uniform2753.CountScreen.starts,card_filter,← sum_add_distrib]
  calc
    _ = ∑ _ : Fin ((row l).plain + 9), (1 : Nat) :=
      sum_congr rfl (fun i _ => contribution valid matchDigits i)
    _ = _ := by simp

private theorem final_bits (z : Nat → Nat) (rs : List Row)
    (len : rs.length = 9) (small : ∀ i : Fin 9, z (12+i.val) < 54)
    (bounds : ∀ bs ∈ rs, ∀ b ∈ bs, b < 10) :
    (mask z 0 0 rs).getLsbD p = true ↔
      ∃ i : Fin 9, threshold p 0 (rs.getD i.val []) ≤ z (12+i.val) := by
  have h (i : Fin rs.length) : z (12+(0+i.val)) < 54 := by
    rw [Nat.zero_add]
    exact small ⟨i.val,i.isLt.trans_eq len⟩
  rw [mask_bit z 0 0 rs h bounds]
  simp only [show (0 : Word) = 0#64 from rfl,BitVec.getLsbD_zero,Bool.false_eq_true,false_or,
    Nat.zero_add]
  constructor
  · rintro ⟨i,hit⟩
    refine ⟨⟨i.val,i.isLt.trans_eq len⟩,?_⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt]
    exact hit
  · rintro ⟨i,hit⟩
    have hi : i.val < rs.length := i.isLt.trans_eq len.symm
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hit
    exact ⟨⟨i.val,hi⟩,hit⟩

private theorem front_eq (l : Layer) : (row l).plain = 12 + extra l := by cases l <;> rfl

private theorem widths (l : Layer) :
    ∀ i : Fin 9, (row l).widths (Fin.natAdd (row l).plain i) = (row l).width := by
  cases l <;> decide +kernel

private theorem full_bits (l : Layer) : ∀ p < 64,
    (full l).getLsbD p = true ↔ p < (row l).pairs+3 := by
  cases l <;> decide +kernel

set_option maxHeartbeats 4000000 in
/-- Clip the sentinel to the appropriate chain width before comparing
against the count model's threshold for an absent visit. -/
private theorem thresholds (l : Layer) : ∀ p < 64, ∀ i : Fin 9,
    min (threshold p 0 ((table l).getD i.val [])) (row l).width =
      if p < (row l).pairs+3 then (row l).cap p i else (row l).width := by
  cases l <;> decide +kernel

private theorem bit_iff (valid : (row l).Valid w) (matchDigits : ∀ i : Fin ((row l).plain+9), d i.val = w i)
    (hp : p < 64) : (pairMask l d).getLsbD p = true ↔
      p < (row l).pairs + 3 ∧ Hits (row l).plain ((row l).cap p) w := by
  let z := fun i => d (i+extra l)
  have val (i : Fin 9) : z (12+i.val) = w (Fin.natAdd (row l).plain i) := by
    unfold z
    rw [show 12+i.val+extra l = (Fin.natAdd (row l).plain i).val by
      change _ = (row l).plain + i.val
      rw [front_eq]
      omega]
    exact matchDigits _
  have small (i : Fin 9) : z (12+i.val) < (row l).width := by
    rw [val]
    exact (valid.1 _).trans_eq (widths l i)
  have bound : (row l).width ≤ 54 := by cases l <;> decide
  have spec (i : Fin 9) :
      threshold p 0 ((table l).getD i.val []) ≤ z (12+i.val) ↔
        p < (row l).pairs+3 ∧ (row l).cap p i ≤ w (Fin.natAdd (row l).plain i) := by
    have e := thresholds l p hp i
    have test := congrArg (fun x => x ≤ z (12+i.val)) e
    rw [min_le_iff,or_iff_left (not_le.mpr (small i))] at test
    rw [test]
    by_cases h : p < (row l).pairs+3
    · rw [if_pos h,and_iff_right h,val i]
    · rw [if_neg h]
      exact iff_of_false (not_le.mpr (small i)) (fun x => h x.1)
  rw [pairMask, final_bits z (table l) (by cases l <;> decide)
    (fun i => (small i).trans_le bound) (by cases l <;> decide)]
  constructor
  · rintro ⟨i,hit⟩
    exact ⟨((spec i).mp hit).1,i,((spec i).mp hit).2⟩
  · rintro ⟨h,i,hit⟩
    exact ⟨i,(spec i).mpr ⟨h,hit⟩⟩

theorem mask_iff (valid : (row l).Valid w) (matchDigits : ∀ i : Fin ((row l).plain+9), d i.val = w i) :
    pairMask l d = full l ↔ (row l).Covers w := by
  constructor
  · intro eq p hp
    have hp' : p < 64 := lt_trans hp (by cases l <;> decide)
    exact ((bit_iff valid matchDigits hp').mp (by rw [eq]; exact (full_bits l p hp').mpr hp)).2
  · intro covered
    apply BitVec.eq_of_getLsbD_eq
    intro p hp
    rw [Bool.eq_iff_iff,bit_iff valid matchDigits hp,full_bits l p hp]
    exact and_iff_left_of_imp (covered p)

theorem passed_iff (valid : (row l).Valid w) (matchDigits : ∀ i : Fin ((row l).plain+9), d i.val = w i) :
    passed l d ↔ (row l).Screened w := by
  have count := count_eq valid matchDigits
  rw [passed,mask_iff valid matchDigits,Uniform2753.CountScreen.Row.Screened,and_iff_right valid,
    and_comm]
  exact and_congr_right (fun _ => by omega)

theorem Done.accepted {s t : MachineState} (out : Done l s t) (valid : (row l).Valid w)
    (matchDigits : ∀ i : Fin ((row l).plain+9), digits s i.val = w i) :
    t.getReg .x10 = 1 ↔ (row l).Screened w := by
  rw [out.result,← passed_iff valid matchDigits,answer]
  by_cases pass : passed l (digits s)
  · rw [if_pos pass]
    exact iff_of_true rfl pass
  · rw [if_neg pass]
    exact iff_of_false (by split <;> decide) pass

end Alias29.U2752.Signer.UpperScreen
