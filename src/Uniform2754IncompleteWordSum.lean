import Uniform2754IncompleteWordRound
import Uniform2754IncompleteTopEval
/-!
The word table of the last block of the Incomplete suffix, summed over the incoming centers
(judeallred-f1, CH40b).

The entry weights of the suffix fold divide by `k!` and keep only the number `a` of names of the
latest word (`IncompleteBlockFold.waveWt`).  So the last block reads its word table only through

  `Σ_{k ≤ a} word good m k (a - k) i / k!`,

and since `den S k (a - k) · k! · 2^k C(a, k) = den S 0 a` (`den_split`), this is the integer
`wsNum` (the numerators weighted by `2^k C(a, k)`) over `den S 0 a`.

`wsChk` compares a table `Ws` rounded up to a multiple of `2^-fw`, by mask and survivor count at
each `(good, a)`, with `wsNum`; `wsChk_spec` is what a successful check means and `ws_le` the bound
on the summed word table.
-/
namespace Uniform2754.IncompleteWordSum

open Finset IncompleteLaw IncompleteWordInt IncompleteWordEval IncompleteWordCert IncompleteSlotEval
  IncompleteTopEval

/-- The numerator over `den S 0 a` of the word table summed over the centers with weights `1/k!`. -/
def wsNum (W : List (List (List ℕ))) (x : ℕ) (good : Bool) (m a i : ℕ) : ℕ :=
  ∑ k ∈ range (a + 1), wnum W x good m k (a - k) i * (2 ^ k * a.choose k)

/-- The same numerator as the kernel evaluates it. -/
def wsNumL (W : List (List (List ℕ))) (x : ℕ) (good : Bool) (m a i : ℕ) : ℕ :=
  ((List.range (a + 1)).map fun k =>
    wnum W x good m k (a - k) i * (2 ^ k * (a.factorial / (k.factorial * (a - k).factorial)))).sum

theorem wsNumL_eq (W : List (List (List ℕ))) (x : ℕ) (good : Bool) (m a i : ℕ) :
    wsNumL W x good m a i = wsNum W x good m a i := by
  unfold wsNumL wsNum
  rw [sum_map_range]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [Nat.choose_eq_factorial_div_factorial (by omega)]

/-- The rounded table `Ws` (by mask and survivor count) against the summed word table at `(good, a)`. -/
def wsChk (S : Spec) (x fw bw : ℕ) (W : List (List (List ℕ))) (good : Bool) (a : ℕ) (Ws : List (List ℕ)) :
    Bool :=
  (List.range 16).all fun m => (List.range (a + 1)).all fun i =>
    decide (wsNumL W x good m a i * 2 ^ fw ≤ (Ws.getD m []).getD i 0 * den S 0 a)
      && decide ((Ws.getD m []).getD i 0 < 2 ^ bw)

/-- **A checked rounded table dominates the summed numerators**, entry by entry. -/
theorem wsChk_spec (S : Spec) (x fw bw : ℕ) (W : List (List (List ℕ))) (good : Bool) (a : ℕ)
    (Ws : List (List ℕ)) (h : wsChk S x fw bw W good a Ws = true) (m : ℕ) (hm : m < 16) (i : ℕ) (hi : i ≤ a) :
    wsNum W x good m a i * 2 ^ fw ≤ (Ws.getD m []).getD i 0 * den S 0 a
      ∧ (Ws.getD m []).getD i 0 < 2 ^ bw := by
  unfold wsChk at h
  rw [List.all_eq_true] at h
  have h1 := h m (List.mem_range.mpr hm)
  rw [List.all_eq_true] at h1
  have h2 := h1 i (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  rw [wsNumL_eq] at h2
  exact h2

/-- The denominator of `k` centers and `a - k` fresh names, with the divisor `k!`, divides the
denominator of `a` fresh names. -/
theorem den_split (S : Spec) (a k : ℕ) (hk : k ≤ a) :
    den S k (a - k) * k.factorial * (2 ^ k * a.choose k) = den S 0 a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + n by omega)
  rw [Nat.add_sub_cancel_left] at hc ⊢
  unfold den
  have e : (32 * S.r) ^ (k + n) = (16 * S.r) ^ k * 2 ^ k * (32 * S.r) ^ n := by
    rw [pow_add, ← mul_pow]; ring_nf
  rw [← hc, e]
  ring

/-- The summed word entry is at most the rounded entry over `2^fw`. -/
theorem ws_le (S : Spec) (hr : 0 < S.r) (x fw : ℕ) (W : List (List (List ℕ))) (good : Bool) (m a i w : ℕ)
    (h : wsNum W x good m a i * 2 ^ fw ≤ w * den S 0 a) :
    ∑ k ∈ range (a + 1), (wnum W x good m k (a - k) i : ℚ≥0) / den S k (a - k) * (k.factorial : ℚ≥0)⁻¹
      ≤ (w : ℚ≥0) / 2 ^ fw := by
  have hd : (0 : ℚ≥0) < den S 0 a := by exact_mod_cast den_pos S hr 0 a
  have e : ∑ k ∈ range (a + 1), (wnum W x good m k (a - k) i : ℚ≥0) / den S k (a - k) * (k.factorial : ℚ≥0)⁻¹
      = (wsNum W x good m a i : ℚ≥0) / den S 0 a := by
    unfold wsNum
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hs := den_split S a k (by omega)
    have hk0 : (0 : ℚ≥0) < den S k (a - k) := by exact_mod_cast den_pos S hr k (a - k)
    have hf : (0 : ℚ≥0) < (k.factorial : ℚ≥0) := by exact_mod_cast k.factorial_pos
    have hs' : (den S 0 a : ℚ≥0) = den S k (a - k) * k.factorial * (2 ^ k * a.choose k : ℕ) := by
      exact_mod_cast hs.symm
    have hc : ((2 ^ k * a.choose k : ℕ) : ℚ≥0) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))).ne'
    rw [hs', Nat.cast_mul (wnum W x good m k (a - k) i) (2 ^ k * a.choose k), mul_div_mul_right _ _ hc,
      ← div_eq_mul_inv, div_div]
  rw [e, div_le_div_iff₀ hd (by positivity)]
  exact_mod_cast h

#print axioms wsChk_spec
#print axioms ws_le

open Lean Elab Command in
/-- `word_sum pfx S x fw bw W Ws` states the sixty checks `pfx_g_a` of the rounded table `Ws` (by
good flag and `a`) against the summed word table of `W`, each by `decide +kernel`, and collects them
as `pfx_all`. -/
elab "word_sum " pfx:ident S:term:max x:term:max fw:term:max bw:term:max W:term:max Ws:term:max :
    command => do
  for g in [0:2] do
    for a in [0:30] do
      let name := mkIdent (pfx.getId.appendAfter s!"_{g}_{a}")
      let gb := if g == 1 then mkIdent ``true else mkIdent ``false
      elabCommand (← `(set_option maxRecDepth 100000 in
        theorem $name : wsChk $S $x $fw $bw $W $gb $(quote a)
            (List.getD (List.getD $Ws $(quote g) []) $(quote a) []) = true := by decide +kernel))
  let tacs (g : Nat) : CommandElabM (Array (TSyntax `tactic)) :=
    (List.range 30).toArray.mapM fun a => do
      let name := mkIdent (pfx.getId.appendAfter s!"_{g}_{a}")
      `(tactic| exact $name)
  let tf ← tacs 0
  let tt ← tacs 1
  elabCommand (← `(theorem $(mkIdent (pfx.getId.appendAfter "_all")) :
      ∀ (good : Bool) (a : ℕ), a < 30 →
        wsChk $S $x $fw $bw $W good a (List.getD (List.getD $Ws good.toNat []) a []) = true := by
    intro good a ha
    cases good
    · interval_cases a
      $[· $tf:tactic]*
    · interval_cases a
      $[· $tt:tactic]*))

/-- Generator (used only through `eval%`). -/
def wsGen (S : Spec) (x fw : ℕ) (W : List (List (List ℕ))) : List (List (List (List ℕ))) :=
  [false, true].map fun good => (List.range 30).map fun a => (List.range 16).map fun m =>
    (List.range (a + 1)).map fun i => cdiv (wsNumL W x good m a i * 2 ^ fw) (den S 0 a)

end Uniform2754.IncompleteWordSum
