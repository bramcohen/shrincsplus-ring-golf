import SignLogImage2752

/-!
The redesign's sign image agrees with the installed signer outside the changed words
(`docs/reduction/FSOwnerImage2752.md` §1, "check loaded code at every changed word").

* `diffs a b i`: the indices (offset by `i`) where two lists of words differ, up to the shorter length.
* `diffs_spec`: an index below both lengths and not in `diffs a b 0` has equal words.
* `agree`: `diffs SignerLog.code Signer.code 0 = SignerLog.changed` (one linear pass in the kernel).
* `same_except`: every word index `i < 7964` outside `changed` fetches the same word in both images,
  and the redesign image has `42` further words.
-/

namespace Alias29.U2752.SignerLog

def diffs : List (BitVec 32) → List (BitVec 32) → ℕ → List ℕ
  | a :: as, b :: bs, i => if a = b then diffs as bs (i+1) else i :: diffs as bs (i+1)
  | _, _, _ => []

theorem diffs_spec : ∀ (a b : List (BitVec 32)) (i k : ℕ), k < a.length → k < b.length →
    i + k ∉ diffs a b i → a.getD k 0 = b.getD k 0
  | [], _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | x :: as, y :: bs, i, k, ha, hb, hn => by
    cases k with
    | zero =>
      simp only [List.getD_cons_zero]
      by_contra ne
      apply hn
      simp [diffs, ne]
    | succ k =>
      simp only [List.getD_cons_succ]
      refine diffs_spec as bs (i+1) k (by simpa using ha) (by simpa using hb) ?_
      intro m
      apply hn
      have e : i + 1 + k = i + (k+1) := by omega
      rw [e] at m
      unfold diffs
      split_ifs <;> simp [m]

set_option maxRecDepth 100000 in
theorem agree : diffs code Signer.code 0 = changed := by decide +kernel

theorem same_except (i : ℕ) (hi : i < 7964) (hc : i ∉ changed) :
    image.code.getD i 0 = Signer.image.code.getD i 0 := by
  have l1 : code.length = 8006 := code_length
  have l2 : Signer.code.length = 7964 := Signer.code_length
  refine diffs_spec code Signer.code 0 i (by omega) (by omega) ?_
  rw [Nat.zero_add, agree]
  exact hc

theorem extra_words : image.code.length = Signer.image.code.length + 42 := by
  rw [code_length, Signer.code_length]

#print axioms agree
#print axioms same_except

end Alias29.U2752.SignerLog
