# Lower search as a function of the logical heap (shape note)

Target: [SignLogAtRequestTraversal2752](SignLogAtRequestTraversal2752.md) §3 "Shared heap, separate
callers" (one transition lemma per case of the capped single-run search, returning "a common next heap
or the same stop case, a common emitted list with Good and the original transfer and budget conclusions
per run"), feeding `R1` and `A5` of [OpenMath2752](OpenMath2752.md) §3.

State today (branch `bramcohen/opus-c1-traversal` at `d7dca4d1d5`): `Traverse.search` gives, for ONE
realization `s` of a configuration, an end heap `H'`, a query list `qs` and a ledger `L'`, all
existential. Two realizations of the same configuration therefore cannot be compared. This note fixes
the statement that makes them functions.

## What is common between realizations

A configuration is `c = ⟨H, phase, L⟩` (`Traverse.Config`). Realizations share the layer `l`, the hash
`h` and the inputs `I = (I.triple, I.tree)`, which are the common triple source array and saved tree of
§3. `Realizes l I H s` constrains only the frame descriptors, the live records up to each END, the
bucket chains of the two root children, the triples, `0x2008` and the registers of `Regs`. It says
nothing about dead slots, caller memory or temporaries, as §3 asks.

## The two functions

    next  l I h : Config → Config
    calls l I h : Config → List Query

Both are defined on the logical fields only, by the same case split as `PhaseReal`:

| phase | `next` | `calls` |
|---|---|---|
| seek | by `seekCase`: full → stopped (Miss); tip → tip; row → row; descend → seek at `H.descend` | `[]` |
| tip | resume at `H.tipped l (tipAnswer l I h H) (firstTwin …)` | `tipCalls′ l I h H` |
| row, active ≥ 2 | first equal partner index `i` in `[curIdx, rowEnd)` (tags of the live records): matched at `H.cursored …`, else seek at `H.advanced` | `[]` |
| row, active 1 | next address of the root bucket list after CUR's record: stopped (offer) at `H.cursored …`, else seek at `H.advanced` | `[]` |
| matched, active ≥ 4 | resume at `H.matched l li ri v (firstTwin H.top.recs v)`, `v = h (pairQuery l I H li ri)` | `[pairQuery l I H li ri]` |
| matched, active 2, 3 | appended, or stopped (Miss) when the bucket has 256 entries or an equal record | `[pairQuery l I H li ri]` |
| resume | the row rule at `H.popped` (below or at the root) | `[]` |
| stopped | itself | `[]` |

The ledger component of `next c` is `c.L` plus the booking already used by each rule (`head`,
`body …`, `rowBook …`, `loopsOnly 2616`), so it is a function of `c` as well.

## The step and the run

    DetStep c s := ∃ t k, Real (next c) t ∧ lex3 (rank l) (next c) c ∧
      Prefix s t k ∧ TracePrefix s t k (calls c) ∧ k + c.L.steps ≤ (next c).L.steps

Each phase rule is restated as `Real c s → c.phase ≠ stopped → DetStep c s`. The existing proofs
already produce exactly these successors. The new content is that the machine branch taken equals the
branch chosen by `next` (`TwinSpec` pins `tw = firstTwin`; `RowOut`/`RootOut` expose the first equal
index or the chain head; the tip reply is `tipAnswer l I h H`).

    trail n c := (List.range n).flatMap (fun m => calls (next^[m] c))
    search_det : Real c s → ∃ n t k,
      (next^[n] c).phase = stopped ∧ (∀ m < n, (next^[m] c).phase ≠ stopped) ∧
      Real (next^[n] c) t ∧ Prefix s t k ∧ TracePrefix s t k (trail n c) ∧ k + c.L.steps ≤ (next^[n] c).L.steps

## The equality the comparison needs

`search_pair`: for two realizations `s₁ s₂` of the same `c` (same `l I h`), the first stopping index
`n` is the same for both, by minimality. Hence they have:
* the same end configuration `next^[n] c`: the same heap, the same stop case (Miss, or `RootHit` with
  the same `x17`/`x18` as functions of the heap), and the same ledger;
* the same emitted list `trail n c`, which is the list `z` of §3 on which `Good` (packet class) is
  proved once;
* separate end states `t₁ t₂`, lengths `k₁ k₂` and step bounds, as §3 allows.

No equality of the two machine states beyond `Realizes` is claimed or needed.

## Items to check while writing (machine side, no new math expected)

1. `tipAnswer`/`tipCalls′`: `tipHeader`, `tipWords` and `extraCalls` read the frame header
   (`Static.header`), `0x2008 = I.tree`, the nine triple words (`Realizes.triples`) and the nonce
   register. The nonce has to be one of the `Regs` registers, or be added to `Realizes`.
2. Row: `RowAt.run` currently drops `skipLabels`/`label` equality from `RowOut`; keep them so that `i`
   is the first equal index.
3. Root row: the chain after CUR is `P.drop (k)`, `k` the position of the record whose link is CUR. The
   addresses of `P` are distinct (`recAddr` is injective below capacity), so `k` is unique.
4. Matched at a root child: the duplicate or overflow test is a function of `H` and `v` (already
   stated as the `ok` split in `match_step`).
