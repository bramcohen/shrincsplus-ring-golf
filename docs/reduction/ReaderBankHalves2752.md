# Materialize guard banks in halves and verify the same 32 subtrees

W21.90 covers just loads 9 through 27, leaving W21.89
separate. Keep one Defs module and two proof modules per
load. At 6263f64d0 use the CellCommon namespace and the
existing NatBank.bit constructor and natBank_bit_eq. For
an illustrative load 17 the declarations have these types.

~~~lean
def part0 : NatBank := eval% NatBank.build (guardFeeLeaf 17) 11 0 2
def part1 : NatBank := eval% NatBank.build (guardFeeLeaf 17) 11 1 2
def gBankQ17 : NatBank := .bit part0 part1

theorem part0_ok : part0 = NatBank.build (guardFeeLeaf 17) 11 0 2
theorem part1_ok : part1 = NatBank.build (guardFeeLeaf 17) 11 1 2

theorem assembled : gBankQ17 = buildGuardFeeBank 17
~~~

The parts belong in Product.GBankQ17. The last statement
stands for the existing gBankQ17_eq in each affected cell
namespace. Use one part equality per proof module and keep
its axiom report. At the cell replace the local natBank_unfold5
and the tree of 31 applications by natBank_bit_eq part0_ok
part1_ok. Keep the gBankQ17_eq report. Unfolding the builder
at depth 12 and stride 1 gives exactly these two children.
This works for either width without any new load hypotheses.

## Kernel check

For each equality refine with natBank_bit_eq four times
on all current goals, then close every remaining equality
by decide +kernel. The target exposes a bit on both sides
for the four levels, the left by the materialized tree,
the right by the build equation. At a node with depth d+1,
base i and stride s, the two child targets have depth d,
stride 2s and bases i and i+s respectively. After j levels
within part p the bases are precisely p+2t with t < 2^j,
in low-bit traversal order. To see this, choosing the right
child adds 2^(j+1), thereby setting bit j of t. The other
child leaves the bit zero. This partitions the new range
without repetition.

After four refinements the targets compare the materialized
subtrees to build at depth seven, base i and stride 32.
Thus every old low-five-bit slice occurs once across the two
proofs. Within a slice the leaves have addresses i+32j with
j < 128. Division by 32 gives unique membership for every
index below 4096, including padded addresses. Kernel equality
of actual trees, rather than any trust in a generator, supplies
the proof. In particular an erroneous leaf in a materialized
half would still cause its subtree decision to fail.

The split into modules changes from low and high consecutive
base ranges to even and odd bases. The two original files
have 16 declarations each. The proposed files each have one
declaration with 16 decisions. If the kernel retains excessive
intermediate terms, split each part theorem into smaller
subgoals in separate declarations and reprice. Keep original
heartbeat, recursion and exponent allowances where necessary.
Do not extrapolate memory from the common number of leaves.

## Incremental estimate

Run python3 -I -B docs/reduction/scripts/ReaderBankHalves2752.py
with the frozen S sizes.tsv. The script counts 77824 leaves,
608 decisions, 3398 B of definitions and 10714 B of proposed
proof fragments. Fragment digest
db0ff6c133032ca86dc043d67882f504891e414d94c2ad068efbca3ea25ac80b.
The original 57 modules total 204545 B. Allow 900 B per
module for scope, options, headers and escaping. Of 139133 B
left reserve 29133 for larger terms, source pass overlap and
wiring. Net −110000 B. Take no credit for shorter StepG
proofs since PC already replaces those bodies. Reprice after
any other changes targeting the same guard files. Allow +35
CPU seconds at zero μG, about 0.92 seconds per part proof.
No launch reduction or timing measurement. Test the largest
load through the consuming guard and replay before adoption.
