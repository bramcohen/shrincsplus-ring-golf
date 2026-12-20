import Uniform2754IncompleteWordTable
import Mathlib.Tactic.Eval
import Mathlib.Tactic.IntervalCases
/-!
The certificate of a word table of the Incomplete suffix (judeallred-f1, CH40b).

A word table is checked in kernel declarations that are each `decide +kernel` on natural numbers
and each hold only a part of the computation in memory:

1. the comparison rows, by chunks of words: `rowsChunk S X c n i = parts.getD i []`
   (`word_rows`, `rows_cert`);
2. each of the 54 blocks `j = 8 Sm + av` with `av ⊆ Sm` in two halves of the word list, against
   entry `j` of two stored lists `VA`, `VB` (`word_blocks`);
3. the combined tables: `combineAll VA VB = W`, one table per `(good, M)`.

`cert` then gives every entry of the word table of the law as a digit of `W` over `den`.

The stored lists are produced by `eval%` at elaboration time.  They are not trusted: each stored
list is used only as the right-hand side of a kernel-checked equation `evaluator = list`, so the
kernel recomputes every value and no axiom enters.  They are `noncomputable def`s where they are
large, which only keeps the compiler from processing the literals; the kernel sees closed terms.

The modules that run these checks set `Elab.async false`: with asynchronous elaboration the memory
of finished checks accumulated over a file (about 45 MB per declaration, measured), with
synchronous elaboration it stays flat.
-/
namespace Uniform2754.IncompleteWordCert

open Finset IncompleteWord IncompleteLaw IncompleteWordInt IncompleteWordEval IncompleteWordTable

/-- The comparison rows of a law in `n` chunks of `c` words. -/
def allChunks (S : Spec) (X c n : ℕ) : List (List (List ℕ)) := (List.range n).map (rowsChunk S X c n)

/-- The comparison rows from checked chunks and the checked concatenation. -/
theorem rows_cert (S : Spec) (X c n : ℕ) (parts : List (List (List ℕ))) (rows : List (List ℕ))
    (hlen : S.count ≤ n * c) (hp : parts.length = n) (h : ∀ i < n, rowsChunk S X c n i = parts.getD i [])
    (hr : parts.flatten = rows) : cRows S X = rows :=
  (rows_of_chunks S X c n parts hlen hp h).trans hr

/-- The first halves of the blocks of a law at `x`, block `(Sm, av)` at index `8 Sm + av`; empty
where `av ⊄ Sm`. -/
def allBlocksA (S : Spec) (x cap : ℕ) (rows : List (List ℕ)) (h : ℕ) : List (List (List ℕ)) :=
  (List.range 128).map fun j =>
    if (j / 8) &&& (j % 8) = j % 8 then blockEval cap ((triples S x (j / 8) (j % 8) rows).take h) else []

/-- The second halves. -/
def allBlocksB (S : Spec) (x cap : ℕ) (rows : List (List ℕ)) (h : ℕ) : List (List (List ℕ)) :=
  (List.range 128).map fun j =>
    if (j / 8) &&& (j % 8) = j % 8 then blockEval cap ((triples S x (j / 8) (j % 8) rows).drop h) else []

/-- The block `(Sm, av)` from its two halves. -/
def blockF (VA VB : List (List (List ℕ))) (Sm av : ℕ) : List (List ℕ) :=
  addLL (VA.getD (Sm * 8 + av) []) (VB.getD (Sm * 8 + av) [])

/-- The tables of all `(good, M)`, at index `16 good + M`. -/
def combineAll (VA VB : List (List (List ℕ))) : List (List (List ℕ)) :=
  (List.range 32).map fun j => combine (blockF VA VB) (decide (16 ≤ j)) (j % 16)

/-- The numerator of the entry `(good, M, k, n, i)` read from the combined tables. -/
def wnum (W : List (List (List ℕ))) (x : ℕ) (good : Bool) (M k n i : ℕ) : ℕ :=
  look (W.getD ((if good then 16 else 0) + M) []) k n / x ^ i % x

/-- **The certificate.**  With the rows, the two halves of the 54 blocks and the combined tables
checked, every entry of the word table of the law with `k + n ≤ cap` is `wnum / den`. -/
theorem cert (S : Spec) (hr : 0 < S.r) (X x cap : ℕ) (hX : S.r < X) (rows : List (List ℕ))
    (hrows : cRows S X = rows) (h : ℕ) (VA VB W : List (List (List ℕ)))
    (hall : ∀ j < 128, (j / 8) &&& (j % 8) = j % 8 →
      blockCheckA S x cap (j / 8) (j % 8) rows h (VA.getD j []) = true
        ∧ blockCheckB S x cap (j / 8) (j % 8) rows h (VB.getD j []) = true)
    (hW : combineAll VA VB = W) (good : Bool) (M k n i : ℕ) (hM : M < 16) (hk : k + n ≤ cap) :
    table (range S.count) S.comp S.fee good M k n i = (wnum W x good M k n i : ℚ≥0) / den S k n := by
  have hV : ∀ Sm < 16, ∀ av < 8, Sm &&& av = av → ∀ k n, k + n ≤ cap →
      look (blockF VA VB Sm av) k n = (wordPoly S Sm av k n).eval x ∧ (wordPoly S Sm av k n).eval 1 < x := by
    intro Sm hSm av hav hs k n hk
    have e1 : (Sm * 8 + av) / 8 = Sm := by omega
    have e2 : (Sm * 8 + av) % 8 = av := by omega
    have hc := hall (Sm * 8 + av) (by omega) (by rw [e1, e2]; exact hs)
    rw [e1, e2, ← hrows] at hc
    exact block_ok2 S X x cap Sm av hX h _ _ hc.1 hc.2 k n hk
  rw [word_table_ok S hr x cap _ hV good M k n i hM hk]
  unfold wnum
  subst hW
  have hj : (if good then 16 else 0) + M < 32 := by split_ifs <;> omega
  have e : (combineAll VA VB).getD ((if good = true then 16 else 0) + M) []
      = combine (blockF VA VB) good M := by
    unfold combineAll
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some, Option.getD_some]
    cases good
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [Nat.mod_eq_of_lt (by omega), decide_eq_false (by omega)]
    · simp only [↓reduceIte]
      rw [show (16 + M) % 16 = M by omega, decide_eq_true (by omega)]
  rw [e]

open Lean Elab Command in
/-- `word_rows pfx S X c n parts` states the `n` chunk checks `pfx_i`, each by `decide +kernel`, and
collects them as `pfx_all`, the hypothesis `h` of `rows_cert`. -/
elab "word_rows " pfx:ident S:term:max X:term:max c:term:max n:num parts:term:max : command => do
  let cnt := n.getNat
  for i in [0:cnt] do
    let name := mkIdent (pfx.getId.appendAfter s!"_{i}")
    elabCommand (← `(set_option maxRecDepth 100000 in
      theorem $name : rowsChunk $S $X $c $n $(quote i) = List.getD $parts $(quote i) [] := by decide +kernel))
  let tacs ← (List.range cnt).toArray.mapM fun i => do
    let name := mkIdent (pfx.getId.appendAfter s!"_{i}")
    `(tactic| exact $name)
  elabCommand (← `(theorem $(mkIdent (pfx.getId.appendAfter "_all")) :
      ∀ i < $n, rowsChunk $S $X $c $n i = List.getD $parts i [] := by
    intro i hi
    interval_cases i
    $[· $tacs:tactic]*))

open Lean Elab Command in
/-- `word_blocks pfx S x cap rows h VA VB` states the checks `pfx_a_j` and `pfx_b_j` of the two
halves of each of the 54 blocks, each by `decide +kernel`, and collects them as `pfx_all`, the
hypothesis `hall` of `cert`. -/
elab "word_blocks " pfx:ident S:term:max x:term:max cap:term:max rows:term:max h:term:max
    VA:term:max VB:term:max : command => do
  let valid (j : Nat) : Bool := (j / 8) &&& (j % 8) == j % 8
  for j in [0:128] do
    if valid j then
      let na := mkIdent (pfx.getId.appendAfter s!"_a_{j}")
      let nb := mkIdent (pfx.getId.appendAfter s!"_b_{j}")
      elabCommand (← `(set_option maxRecDepth 100000 in
        theorem $na : blockCheckA $S $x $cap ($(quote j) / 8) ($(quote j) % 8) $rows $h
            (List.getD $VA $(quote j) []) = true := by decide +kernel))
      elabCommand (← `(set_option maxRecDepth 100000 in
        theorem $nb : blockCheckB $S $x $cap ($(quote j) / 8) ($(quote j) % 8) $rows $h
            (List.getD $VB $(quote j) []) = true := by decide +kernel))
  let tacs ← (List.range 128).toArray.mapM fun j => do
    if valid j then
      let na := mkIdent (pfx.getId.appendAfter s!"_a_{j}")
      let nb := mkIdent (pfx.getId.appendAfter s!"_b_{j}")
      `(tactic| exact ⟨$na, $nb⟩)
    else `(tactic| exact absurd hv (by decide))
  elabCommand (← `(theorem $(mkIdent (pfx.getId.appendAfter "_all")) :
      ∀ j < 128, (j / 8) &&& (j % 8) = j % 8 →
        blockCheckA $S $x $cap (j / 8) (j % 8) $rows $h (List.getD $VA j []) = true
          ∧ blockCheckB $S $x $cap (j / 8) (j % 8) $rows $h (List.getD $VB j []) = true := by
    intro j hj hv
    interval_cases j
    $[· $tacs:tactic]*))

#print axioms cert
#print axioms rows_cert

end Uniform2754.IncompleteWordCert
