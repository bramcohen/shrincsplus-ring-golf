import Top2752Scan
import TopHashReply
import JoinLabelWords

/-!
# Slot words, twin flags and labels of the HT3 scan

Status: proves the pure facts behind points 2 and 3 of KeygenTieRefinement.md; not shown: any
machine run (the machine side is `HT3MatchedFields2752.Record` and `Twins`).

Statement.
* Words. A reply `a` is stored as the two words `lo a = a[0,64)` and `TopHash.high a`
  (digit below 131 at bit 56, then bits 64..119).
  - `merkle_words`: `(merkleNodeOf a).toNat = (lo a).toNat + 2^64 * (TopHash.high a).toNat`;
  - `merkle_eq_iff`: two replies give the same node iff both words agree, so the machine's
    twin test (`Matched.equal`) is equality of node values.
* Label. `label_merkle`: `a.toNat % 2^120 % m = (merkleNodeOf a).toNat % 2^120 % m`, the residue
  that `HT3MatchedFields2752.Record.label` stores, is the one `agree` compares.
  `fits_modulus`: every join modulus `modulus j` (`1 ≤ j < 412`) satisfies `JoinLabel.Fits`, so
  `JoinLabel.compute_val` applies at every join.
* Flags. `insert vs fs v` is the machine's insertion: compare `v` with the older values in order;
  at the first equal one set its flag and the new flag, otherwise add a clear flag. It reports
  whether a twin was found.
  - `Flagged vs fs`: one flag per value, set iff the value occurs at least twice;
  - `insert_flagged`: insertion keeps `Flagged`;
  - `insert_found`: a twin is found iff `v` already occurs, and `nodup_snoc` with it:
    `(vs ++ [v]).Nodup ↔ vs.Nodup ∧ found = false`, so x26 tracks `St.twins`;
  - `flag_false_iff`: a clear flag means the value occurs once, which is `loneB`'s test.
-/

namespace Alias29.U2752.Top.Flags
open ShrincsGolf
open Alias29.Images.FieldTree (Node merkleNodeOf)
set_option autoImplicit false

/-! ### Words -/

theorem mid_toNat (a : BitVec 256) : (TopHash.mid a).toNat = a.toNat / 2^64 % 2^56 := by
  unfold TopHash.mid
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.extractLsb'_toNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  generalize a.toNat / 2^64 = y
  have h1 : y % 2^64 * 2^8 % 2^64 = (y % 2^56) * 2^8 := by
    rw [show (2:Nat)^64 = 2^56 * 2^8 by norm_num, Nat.mul_mod_mul_right,
      Nat.mod_mod_of_dvd _ (by norm_num)]
  rw [h1, Nat.mul_div_cancel _ (by positivity)]

theorem digit_toNat (a : BitVec 256) : (TopHash.digit a).toNat = a.toNat / 2^128 % 2^64 % 131 := by
  unfold TopHash.digit
  rw [RiscvZkvm.Rv64.rv64_remu, if_neg (by decide), BitVec.toNat_umod, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem digit_lt (a : BitVec 256) : (TopHash.digit a).toNat < 131 := by
  rw [digit_toNat]; exact Nat.mod_lt _ (by decide)

theorem high_toNat (a : BitVec 256) : (TopHash.high a).toNat = (TopHash.digit a).toNat * 2^56 + (TopHash.mid a).toNat := by
  unfold TopHash.high
  have hm : (TopHash.mid a).toNat < 2^56 := by rw [mid_toNat]; exact Nat.mod_lt _ (by positivity)
  have hd := digit_lt a
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.shiftLeft_eq]

theorem merkle_toNat (a : BitVec 256) :
    (merkleNodeOf a).toNat = a.toNat % 2^120 + (a.toNat / 2^128 % 2^64 % 131) * 2^120 := by
  unfold merkleNodeOf
  have h1 : (a.extractLsb' 0 120).toNat = a.toNat % 2^120 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have h2 : (a.extractLsb' 128 64).toNat = a.toNat / 2^128 % 2^64 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_ofNat, h1, h2]
  have : a.toNat / 2^128 % 2^64 % Alias29.Images.FieldTree.HI_A < 131 := by
    exact Nat.mod_lt _ (by decide)
  show (a.toNat % 2^120 + a.toNat / 2^128 % 2^64 % Alias29.Images.FieldTree.HI_A * 2^120) % 2^129 = _
  have e : Alias29.Images.FieldTree.HI_A = 131 := rfl
  rw [e] at this ⊢
  have : a.toNat % 2^120 < 2^120 := Nat.mod_lt _ (by positivity)
  omega

theorem merkle_words (a : BitVec 256) :
    (merkleNodeOf a).toNat = (a.extractLsb' 0 64).toNat + 2^64 * (TopHash.high a).toNat := by
  rw [merkle_toNat, high_toNat, digit_toNat, mid_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero]
  have : a.toNat % 2^120 = a.toNat % 2^64 + 2^64 * (a.toNat / 2^64 % 2^56) := by
    have := Nat.mod_mul_right_div_self a.toNat (2^64) (2^56)
    have := Nat.div_add_mod (a.toNat % 2^120) (2^64)
    rw [show (2:Nat)^120 = 2^64 * 2^56 by norm_num] at *
    rw [Nat.mod_mul_right_mod] at *
    omega
  rw [this]
  ring

theorem merkle_eq_iff (a a' : BitVec 256) :
    merkleNodeOf a = merkleNodeOf a' ↔
      a.extractLsb' 0 64 = a'.extractLsb' 0 64 ∧ TopHash.high a = TopHash.high a' := by
  constructor
  · intro e
    have e' := congrArg BitVec.toNat e
    rw [merkle_words, merkle_words] at e'
    have l1 := (a.extractLsb' 0 64).isLt
    have l2 := (a'.extractLsb' 0 64).isLt
    have q : (a.extractLsb' 0 64).toNat = (a'.extractLsb' 0 64).toNat := by omega
    refine ⟨BitVec.eq_of_toNat_eq q, BitVec.eq_of_toNat_eq ?_⟩
    omega
  · rintro ⟨e1, e2⟩
    apply BitVec.eq_of_toNat_eq
    rw [merkle_words, merkle_words, e1, e2]

/-! ### Labels -/

theorem label_merkle (a : BitVec 256) (m : Nat) :
    a.toNat % 2^120 % m = (merkleNodeOf a).toNat % 2^120 % m := by
  rw [merkle_toNat]
  congr 1
  have : a.toNat % 2^120 < 2^120 := Nat.mod_lt _ (by positivity)
  omega

theorem agree_merkle (j : Nat) (a b : BitVec 256) :
    agree j (merkleNodeOf a) (merkleNodeOf b) =
      (a.toNat % 2^120 % modulus j == b.toNat % 2^120 % modulus j) := by
  rw [agree, ← label_merkle, ← label_merkle]

theorem fits_modulus : ∀ j, 1 ≤ j → j < 412 → Uniform2752.JoinLabel.Fits (modulus j) := by
  unfold Uniform2752.JoinLabel.Fits modulus
  decide +kernel

/-! ### Twin flags -/

/-- The machine's insertion of `v` after `vs`: the first equal older value gets its flag set,
and so does the new one. The flag `true` reports a twin. -/
def insert (vs : List Node) (fs : List Bool) (v : Node) : List Bool × Bool :=
  match vs.findIdx? (· == v) with
  | some i => (fs.set i true ++ [true], true)
  | none => (fs ++ [false], false)

/-- One flag per value, set iff the value occurs at least twice. -/
def Flagged (vs : List Node) (fs : List Bool) : Prop :=
  fs.length = vs.length ∧ ∀ i (hi : i < vs.length),
    (fs.getD i false = true ↔ 2 ≤ vs.count vs[i])

theorem flagged_nil : Flagged [] [] := ⟨rfl, fun _ hi => absurd hi (by simp)⟩

theorem insert_found (vs : List Node) (fs : List Bool) (v : Node) :
    (insert vs fs v).2 = true ↔ v ∈ vs := by
  unfold insert
  split
  · rename_i i hi
    simp only [true_iff]
    obtain ⟨hlt, hv, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    simp only [beq_iff_eq] at hv
    exact hv ▸ List.getElem_mem hlt
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff]
    intro hv
    rw [List.findIdx?_eq_none_iff] at hn
    simpa using hn v hv

theorem nodup_snoc (vs : List Node) (v : Node) : (vs ++ [v]).Nodup ↔ vs.Nodup ∧ v ∉ vs := by
  rw [List.nodup_append]
  simp only [List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
    true_and, List.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun hv => h2 v hv v rfl rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a ha b hb => by subst hb; intro e; subst e; exact h2 ha⟩

theorem insert_flagged {vs : List Node} {fs : List Bool} (hf : Flagged vs fs) (v : Node) :
    Flagged (vs ++ [v]) (insert vs fs v).1 := by
  obtain ⟨hl, hc⟩ := hf
  have last : ∀ (w : vs.length < (vs ++ [v]).length), (vs ++ [v])[vs.length] = v :=
    fun w => by simp
  have older : ∀ i (hin : i < vs.length) (w : i < (vs ++ [v]).length),
      (vs ++ [v])[i] = vs[i] := fun i hin w => List.getElem_append_left hin
  unfold insert
  split
  · rename_i i0 hi0
    obtain ⟨hlt, hv, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi0
    simp only [beq_iff_eq] at hv
    have pos : 1 ≤ vs.count v := List.count_pos_iff.mpr (hv ▸ List.getElem_mem hlt)
    refine ⟨by simp [hl], fun i hi => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi
    rw [List.count_append]
    by_cases hin : i < vs.length
    · rw [older i hin]
      have gd : (fs.set i0 true ++ [true]).getD i false = (fs.set i0 true).getD i false := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp [hl]; omega)]
      rw [gd]
      by_cases e : i0 = i
      · subst e
        have g1 : (fs.set i0 true).getD i0 false = true := by
          simp [List.getD_eq_getElem?_getD, hl, hlt]
        rw [g1, hv, List.count_singleton_self]
        simp only [true_iff]
        omega
      · have g1 : (fs.set i0 true).getD i false = fs.getD i false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set, if_neg e]
        rw [g1, hc i hin]
        by_cases ev : vs[i] = v
        · have two : 2 ≤ vs.count v := by
            rw [← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get]
            rcases Nat.lt_or_gt_of_ne e with h | h
            · exact ⟨⟨i0, hlt⟩, ⟨i, hin⟩, h, hv.symm, ev.symm⟩
            · exact ⟨⟨i, hin⟩, ⟨i0, hlt⟩, h, ev.symm, hv.symm⟩
          rw [ev]
          constructor <;> intro _ <;> omega
        · have z : List.count vs[i] [v] = 0 :=
            List.count_eq_zero_of_not_mem (by simpa using ev)
          rw [z, Nat.add_zero]
    · have hi' : i = vs.length := by omega
      subst hi'
      rw [last, List.count_singleton_self]
      have g1 : (fs.set i0 true ++ [true]).getD vs.length false = true := by
        simp [List.getD_eq_getElem?_getD, hl]
      rw [g1]
      simp only [true_iff]
      omega
  · rename_i hn
    rw [List.findIdx?_eq_none_iff] at hn
    have hv : v ∉ vs := fun hv => by simpa using hn v hv
    refine ⟨by simp [hl], fun i hi => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi
    rw [List.count_append]
    by_cases hin : i < vs.length
    · rw [older i hin]
      have gd : (fs ++ [false]).getD i false = fs.getD i false := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      rw [gd, hc i hin]
      have ne : vs[i] ≠ v := fun e => hv (e ▸ List.getElem_mem hin)
      have z : List.count vs[i] [v] = 0 := List.count_eq_zero_of_not_mem (by simpa using ne)
      rw [z, Nat.add_zero]
    · have hi' : i = vs.length := by omega
      subst hi'
      rw [last, List.count_singleton_self, List.count_eq_zero_of_not_mem hv]
      have g1 : (fs ++ [false]).getD vs.length false = false := by
        simp [List.getD_eq_getElem?_getD, hl]
      rw [g1]
      simp

theorem flag_false_iff {vs : List Node} {fs : List Bool} (hf : Flagged vs fs) {i : Nat}
    (hi : i < vs.length) : fs.getD i false = false ↔ vs.count vs[i] = 1 := by
  have h := hf.2 i hi
  have pos : 1 ≤ vs.count vs[i] := List.count_pos_iff.mpr (List.getElem_mem hi)
  constructor
  · intro e
    rw [e] at h
    simp only [Bool.false_eq_true, false_iff] at h
    omega
  · intro e
    cases hb : fs.getD i false
    · rfl
    · rw [hb] at h
      have := h.mp rfl
      omega

end Alias29.U2752.Top.Flags
