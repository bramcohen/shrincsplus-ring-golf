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

## Keygen name resolution

In the norvt2 probe at c9a4bd4c9 the three witness types in KeygenRootPackets resolve to the nearer Keygen.Result, a proposition-valued function. The candidate of a symRun equality must have the underlying type of the returned option. The declarations of symRun and its result in Alias29Rv identify this as _root_.ShrincsGolfCandidate.M167_2832.Machine.Rv.Result. Supply that exact type for init.res, next0.res and next1.res. The getD default and quotation are unchanged. The original proof by Eq.refl of the successful option is still required for each input. A textual namespace audit of the 233 calling files found only this file nested beneath a different Result declaration in its imports. It cannot exclude every ambiguity from opened namespaces. The separate failure in Alias29TreeStep concerns tactic expansion in the base.

## Application to the current signer

At c4f13d12f on the 3e604e076 base the sorted client list has 239
modules. With storeHead in SignLogStoreSite2752 the script emits
1170 witnesses. SHA256 of the script's stdout is
a0aadb402719377bbfda733ba57447d4d90ee6bfe2522c0f7658064f27efd125.
The net cost including retirement is 193996 Lean bytes. Of these
111116 are in the 41-root module set on d567274d44. Other clients
of the retired commands need the same expansion to remain usable.
