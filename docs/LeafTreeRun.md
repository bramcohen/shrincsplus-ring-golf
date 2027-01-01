# All 412 HT3 leaves in the 2752 images

[LeafTreeRun](../src/LeafTreeRun.lean) proves a single interpreter
equality for the complete HT3 leaf subroutine of each deployed image.
The theorem is `Alias29.U2752.LeafAll.tree`. Its entry conditions are
the prologue PC (5956 or 24068), a zero tree index in x11 and the
128-bit seed read from the doublewords at addresses 16 and 24. It
works for an arbitrary fixed answer function and all remaining fuel.

## Execution

[LeafTreeTrace](../src/LeafTreeTrace.lean) records the actual PRF
answers, the converter entry and the complete group run. Every
transition keeps the two seed words, link, stack and previous
output triples. [TreeLeafFixed2752](../src/TreeLeafFixed2752.lean)
gives the fixed-answer interpreter equality for each group's PRF.
The [group frame](LeafGroupFrame.md) supplies the next entry.

The subroutine executes 34 groups of twelve leaves and one group of
four. The 447 PRF calls and 380,276 chain calls each use one HASH
block. Cycle totals include the charge of 130 cycles per block.

| Interval | Image | Instructions | Cycles | HASH blocks |
|---|---|---:|---:|---:|
| Full group | Keygen | 853,480 | 2,538,727 | 11,089 |
| Full group | Signer | 910,276 | 2,595,559 | 11,089 |
| Final group | Keygen | 196,960 | 718,591 | 3,697 |
| Final group | Signer | 215,892 | 737,535 | 3,697 |
| All groups plus prologue | Keygen | 29,215,287 | 87,035,316 | 380,723 |
| All groups plus prologue | Signer | 31,165,283 | 88,986,548 | 380,723 |

At return, x4 is 412 and x3 points just past the 412 records.
`Returned.saved` gives preservation of the caller and tree index at
`0xb2000` and `0xb2008`. `Returned.written` proves that each leaf's
nine exported doublewords survive all later leaves and groups.

## Failure-log signer

[SignLogHT3Leaves2752](../src/SignLogHT3Leaves2752.lean) proves the
same costs on the failure-log image. `TopLeaves.tree` starts at
`0x5e04` with tree number zero, the two key words and any return
address. [The execution proof](../src/SignLogLeafExecution2752.lean)
restores the return link on both images and uses determinism to
identify the final machine state. It gives the interpreter equation
for every continuation fuel and a fixed-hash segment to that state.

`TopLeaves.invocation` runs from the call at `0x5808` to `0x583c`
in 31,165,296 instructions and 88,986,561 cycles, including 380,723
HASH blocks. The 412 outputs and all 389,340 mark slots survive
packet setup. The original signer supplies the intermediate mark
witnesses. Both executions reach the same leaf return state.
The log count is still zero. The internal tree remains to be run.

## Callers

[LeafTreeCall](../src/LeafTreeCall.lean) includes the call and
the first nine instructions after the return. Both theorems end
with the next packet ports ready and all outputs still present.

| Theorem | Start | End PC | Instructions | Cycles |
|---|---|---:|---:|---:|
| `LeafAll.keygen` | Actual keygen loader | `0x117c` | 29,215,308 | 87,035,337 |
| `LeafAll.signer` | Tree call at `0x5808` | `0x583c` | 31,165,296 | 88,986,561 |

Keygen starts from the supplied secret key and the actual loader.
Signing takes the tree-call PC, a zero tree index and the key buffer
as inputs. Both counts include all 380,723 HASH blocks. These results
cover the leaf computation and handoff. [The retained mark proof](LeafRetained.md)
connects the signer registers to the reveal loads. The following
internal tree work and agreement with mathematical leaf values
require separate proofs.
