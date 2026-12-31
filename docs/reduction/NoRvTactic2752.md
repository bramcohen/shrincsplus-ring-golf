# Kernel-checked execution witnesses without a command elaborator

W22.I25 | stage 2 | astra-w22 | high implementation risk | main 7eb47ddeb | 0 incremental μG | bytes and CPU pending, no savings assumed

## Argument

For each closed execution term t of type Option Result, materialize a candidate r using the existing Mathlib eval% term elaborator and the derived Lean.ToExpr instance for Result. Make candidate selection total by taking the value of a successful result or the fixed record consisting of the initial state, zero program counter, fuel stop and two zero counters. Treat the candidate as arbitrary data.

For example, replace the first command in Alias29Blocks by the following declarations in its original namespace.

```lean
abbrev b0.res : Result := eval% ((symRun {} c0 p0 13).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem b0 : (symRun {} c0 p0 13) = some b0.res := Eq.refl (some b0.res)
#print axioms b0
```

The equality proof has inferred type some r = some r. Its expected type is t = some r. The kernel must check definitional equality of t and some r to accept this proof. If t reduces to none then distinct constructors prevent acceptance for every candidate, including the fallback. If t reduces to some v then constructor injectivity gives v = r from the accepted equality. This argument uses no specification or trust assumption for the candidate evaluator. No decision procedure for equality of symbolic results is required. The same argument covers pathRun.

The old declaration builder installs a safe result definition with abbreviation hints and a theorem proved by reflexivity at the right side. Preserve both names, both types, and the execution expression verbatim. Existing uses of the equality theorem continue to receive precisely the same proposition. Existing projections need reduction of the materialized result, so keep it transparent. The new literal may differ in internal expression sharing. Build time, peak memory and reduction at downstream callers require queue validation.

## Coverage

The initial scope table covers 922 calls in 207 modules across revisions. The main tree has 1169 calls in 233 modules, including four pathRun calls in VerifierPositionCode. Its only references to the other commands are inside the retired implementation. Two scope modules containing four calls are absent from main. Apply the same rule when integrating those modules. Replace direct imports of the command module by Alias29RvPath and Mathlib.Tactic.Eval. Drop the command module and its Lake entry when no clients remain. Check all emitted axiom reports before claiming validation.

## Main rewrite

Run scripts/NoRvTactic2752.py on the sorted paths returned by a Git search in src for lines starting with `shrincs_block ` or equal to `import Alias29RvTactic` at 7eb47ddeb. Its output SHA256 is 04dd1190e98926a0647263b0ccb2fd9ee22277dcb89418b2b62809e9ea0a4705. Remove the retired module and its Lake entry separately. The rewrite adds 193640 net raw Lean bytes including the axiom probes. It covers 233 calling files and 11 direct importers with six in common. The 918 scope calls present on main match module, name and exact run expression. The four remaining calls are sideTest, leftPair and rightPair from SignLogSeekRootRows2752 and storeHead from SignLogStoreSite2752. Run the same script on those files where they exist. All 1169 main equalities preserve their inputs. No queue result is assumed.

Eight unrelated existing macros remain in seven changed clients. Those occur in Alias29PreBlocks, Alias29PreTools, Alias29SrBatch, Alias29SrBatchUBlk, Alias29SrSort, Alias29TreePoly and SignPackSplit. This pass only retires Alias29RvTactic.

## S cohort audit

Run scripts/NoRvTacticScope2752.py with the frozen alias-goals.tsv. It checks all 540 S goals in 125 modules by matching the original command at the frozen source line, verifying the new result, equality and axiom query, then undoing just those changes and the import redirect and checking byte equality with main. Its output for 17a7637b3 has SHA256 db7bb899caef57cecb4b2bd71fc91020f35c5e293707b0e3272ccef3406c800a. The script uses Git objects for both revisions. SignEntry2752 alone differs between the frozen S goal sources and main. Both have the same setup command. The change to Images2752 on main remains intact.

The 125 calling modules add 92006 raw bytes. Three more S files, Alias29Fetch, Alias29Sim and HT3FrameRows2752, change only their imports at 25 bytes each. The resulting S delta of 92081 agrees with the frozen cross-cohort ledger ae584e9a069d540dbdc04c97f19df97cf1db8771d64b0793a6fcaad5ea1a2f48. In the selected submission inventory use +92081 S, +65331 signer, +1487 written and −6723 retired once, for +152176 raw bytes including 18775 bytes of axiom queries. This replaces the whole-main count for forecasting. No CPU change measured yet.
