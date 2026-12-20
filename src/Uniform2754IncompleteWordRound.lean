import Uniform2754IncompleteWordCert
import Uniform2754IncompleteSlotEval
/-!
Rounding a word table of the Incomplete suffix to a dyadic table (judeallred-f1, CH40b).

The word table of a law is exact: `wnum W x good M k n i` over `den S k n`, with numerators of up
to 560 bits packed in base `x`.  The fold multiplies these numerators into packed numbers whose
digits must stay narrow, so the suffix step uses a table `Wr` rounded up to a multiple of `2^-fw`,
kept as plain lists by `n`, mask and survivor count at each `(good, k)`.

`wrChk` compares every entry with the exact one: digit `i` of the cell `(k, n)` of mask `m`, times
`2^fw`, against the stored entry times `den S k n`, and the stored entry against `2^bw`.  The
sixteen masks are walked in step with the stored lists, so each digit costs a few kernel steps.
`wrChk_spec` is what a successful check means, and `wr_le` the bound on the word table.
-/
namespace Uniform2754.IncompleteWordRound

open Finset IncompleteLaw IncompleteWordInt IncompleteWordEval IncompleteWordCert IncompleteSlotEval

/-- The digits of one cell: `fuel` digits of `c` in base `x` against the list `ws`. -/
def chkI (x d fw bw : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | f + 1, c, ws =>
    decide (c % x * 2 ^ fw ≤ ws.headD 0 * d) && decide (ws.headD 0 < 2 ^ bw)
      && chkI x d fw bw f (c / x) ws.tail

/-- The sixteen masks at one `(k, n)`: the heads of `rows` against the lists `wms`. -/
def chkM (x d fw bw fuel : ℕ) : List (List ℕ) → List (List ℕ) → Bool
  | [], _ => true
  | r :: rs, wms => chkI x d fw bw fuel (r.headD 0) (wms.headD []) && chkM x d fw bw fuel rs wms.tail

/-- All `n` at one `k`. -/
def chkN (S : Spec) (x fw bw k : ℕ) : ℕ → ℕ → List (List ℕ) → List (List (List ℕ)) → Bool
  | 0, _, _, _ => true
  | f + 1, n, rows, ws =>
    chkM x (den S k n) fw bw (k + n + 1) rows (ws.headD [])
      && chkN S x fw bw k f (n + 1) (rows.map List.tail) ws.tail

/-- The rounded table `Wr` (by `n`, mask, survivor count) against the word table at `(good, k)`. -/
def wrChk (S : Spec) (x fw bw : ℕ) (W : List (List (List ℕ))) (good : Bool) (k : ℕ)
    (Wr : List (List (List ℕ))) : Bool :=
  chkN S x fw bw k (30 - k) 0
    ((List.range 16).map fun m => (W.getD ((if good then 16 else 0) + m) []).getD k []) Wr

open IncompleteMaskEval IncompletePoly2 in
theorem chkI_spec (x d fw bw : ℕ) : ∀ fuel c ws, chkI x d fw bw fuel c ws = true →
    ∀ i < fuel, c / x ^ i % x * 2 ^ fw ≤ ws.getD i 0 * d ∧ ws.getD i 0 < 2 ^ bw := by
  intro fuel
  induction fuel with
  | zero => intro c ws _ i hi; omega
  | succ f ih =>
    intro c ws h i hi
    unfold chkI at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => rw [pow_zero, Nat.div_one, getD_zero_headD]; exact h.1
    | succ i =>
      have := ih (c / x) ws.tail h.2 i (by omega)
      rwa [Nat.div_div_eq_div_mul, ← pow_succ', getD_tail] at this

open IncompleteMaskEval IncompletePoly2 in
theorem chkM_spec (x d fw bw fuel : ℕ) : ∀ rows wms, chkM x d fw bw fuel rows wms = true →
    ∀ m < rows.length, ∀ i < fuel,
      (rows.getD m []).headD 0 / x ^ i % x * 2 ^ fw ≤ (wms.getD m []).getD i 0 * d
        ∧ (wms.getD m []).getD i 0 < 2 ^ bw := by
  intro rows
  induction rows with
  | nil => intro wms _ m hm; simp at hm
  | cons r rs ih =>
    intro wms h m hm i hi
    unfold chkM at h
    simp only [Bool.and_eq_true] at h
    cases m with
    | zero =>
      rw [List.getD_cons_zero, getD_zero_headD]
      exact chkI_spec x d fw bw fuel _ _ h.1 i hi
    | succ m =>
      have := ih wms.tail h.2 m (by simpa using hm) i hi
      rwa [getD_tail] at this

open IncompleteMaskEval IncompletePoly2 in
theorem chkN_spec (S : Spec) (x fw bw k : ℕ) : ∀ f n0 rows ws, chkN S x fw bw k f n0 rows ws = true →
    ∀ n < f, ∀ m < rows.length, ∀ i < k + (n0 + n) + 1,
      (rows.getD m []).getD n 0 / x ^ i % x * 2 ^ fw ≤ ((ws.getD n []).getD m []).getD i 0 * den S k (n0 + n)
        ∧ ((ws.getD n []).getD m []).getD i 0 < 2 ^ bw := by
  intro f
  induction f with
  | zero => intro n0 rows ws _ n hn; omega
  | succ f ih =>
    intro n0 rows ws h n hn m hm i hi
    unfold chkN at h
    simp only [Bool.and_eq_true] at h
    cases n with
    | zero =>
      have := chkM_spec x (den S k n0) fw bw (k + n0 + 1) rows (ws.headD []) h.1 m hm i (by omega)
      rwa [← getD_zero_headD, ← getD_zero_headD] at this
    | succ n =>
      have := ih (n0 + 1) (rows.map List.tail) ws.tail h.2 n (by omega) m (by simpa using hm) i (by omega)
      rwa [getD_map0 List.tail rows m [] [] rfl, getD_tail, getD_tail,
        show n0 + 1 + n = n0 + (n + 1) by omega] at this

/-- **A checked rounded table dominates the word table**, entry by entry. -/
theorem wrChk_spec (S : Spec) (x fw bw : ℕ) (W : List (List (List ℕ))) (good : Bool) (k : ℕ)
    (Wr : List (List (List ℕ))) (h : wrChk S x fw bw W good k Wr = true) (n : ℕ) (hn : k + n ≤ 29)
    (m : ℕ) (hm : m < 16) (i : ℕ) (hi : i ≤ k + n) :
    wnum W x good m k n i * 2 ^ fw ≤ ((Wr.getD n []).getD m []).getD i 0 * den S k n
      ∧ ((Wr.getD n []).getD m []).getD i 0 < 2 ^ bw := by
  unfold wrChk at h
  have := chkN_spec S x fw bw k (30 - k) 0 _ Wr h n (by omega) m (by simpa using hm) i (by omega)
  have e : ((List.range 16).map fun m => (W.getD ((if good then 16 else 0) + m) []).getD k []).getD m []
      = (W.getD ((if good then 16 else 0) + m) []).getD k [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]; rfl
  rw [e, zero_add] at this
  exact this

/-- The word entry is at most the rounded entry over `2^fw`. -/
theorem wr_le (S : Spec) (hr : 0 < S.r) (x fw : ℕ) (W : List (List (List ℕ))) (good : Bool) (m k n i w : ℕ)
    (h : wnum W x good m k n i * 2 ^ fw ≤ w * den S k n) :
    (wnum W x good m k n i : ℚ≥0) / den S k n ≤ (w : ℚ≥0) / 2 ^ fw := by
  have hd : (0 : ℚ≥0) < den S k n := by exact_mod_cast den_pos S hr k n
  rw [div_le_div_iff₀ hd (by positivity)]
  exact_mod_cast h

#print axioms wrChk_spec
#print axioms wr_le

open Lean Elab Command in
/-- `word_round pfx S x fw bw W Wr` states the sixty checks `pfx_g_k` of the rounded table `Wr` (by
good flag and `k`) against the word table `W`, each by `decide +kernel`, and collects them as
`pfx_all`. -/
elab "word_round " pfx:ident S:term:max x:term:max fw:term:max bw:term:max W:term:max Wr:term:max :
    command => do
  for g in [0:2] do
    for k in [0:30] do
      let name := mkIdent (pfx.getId.appendAfter s!"_{g}_{k}")
      let gb := if g == 1 then mkIdent ``true else mkIdent ``false
      elabCommand (← `(set_option maxRecDepth 100000 in
        theorem $name : wrChk $S $x $fw $bw $W $gb $(quote k)
            (List.getD (List.getD $Wr $(quote g) []) $(quote k) []) = true := by decide +kernel))
  let tacs (g : Nat) : CommandElabM (Array (TSyntax `tactic)) :=
    (List.range 30).toArray.mapM fun k => do
      let name := mkIdent (pfx.getId.appendAfter s!"_{g}_{k}")
      `(tactic| exact $name)
  let tf ← tacs 0
  let tt ← tacs 1
  elabCommand (← `(theorem $(mkIdent (pfx.getId.appendAfter "_all")) :
      ∀ (good : Bool) (k : ℕ), k < 30 →
        wrChk $S $x $fw $bw $W good k (List.getD (List.getD $Wr good.toNat []) k []) = true := by
    intro good k hk
    cases good
    · interval_cases k
      $[· $tf:tactic]*
    · interval_cases k
      $[· $tt:tactic]*))

/-- Generator (used only through `eval%`). -/
def wrGen (S : Spec) (x fw : ℕ) (W : List (List (List ℕ))) (good : Bool) (k : ℕ) : List (List (List ℕ)) :=
  (List.range (30 - k)).map fun n => (List.range 16).map fun m => (List.range (k + n + 1)).map fun i =>
    cdiv (wnum W x good m k n i * 2 ^ fw) (den S k n)

def wrGenAll (S : Spec) (x fw : ℕ) (W : List (List (List ℕ))) : List (List (List (List (List ℕ)))) :=
  [false, true].map fun good => (List.range 30).map fun k => wrGen S x fw W good k

end Uniform2754.IncompleteWordRound
