# HT3 signer marks at both frame-64 exits

[Launch.signer_route64_values](../src/HT3RouteMarks2752.lean) starts
from the loaded signer for an arbitrary key, message and fixed HASH.
It returns the [frame-64 route](HT3LaunchRoute2752.md) and a
`Signer64` witness. Both continuations reach PC `0x5a3c` with the
stack at `0x18d0`, control pointer `0xb2000`, saved return address
`0x1010`, root pointer `0x92040` and the HASH ports restored.

| Comparison | Frame in x4 | Maximum instructions | Maximum cycles | HASH blocks |
|---|---:|---:|---:|---:|
| Miss | 256 | 31,227,832 | 89,051,155 | 380,737 |
| Match | 520 | 31,227,906 | 89,051,376 | 380,738 |

These cumulative bounds include the initial four instructions. The
`route` field retains the reply comparison, exact branch costs and
pending records. On a match, [Signer64.next_tip](../src/HT3RouteMarksTip.lean)
identifies the next one-block request with `wireFoldLeaf 3 0 8` on
leaf eight's three ideal endpoints. The empty frame supplies nonce
zero and header `0x83100` before the three endpoint high bits are
inserted. The result stops before that HASH.

## Where the values come from

[loaded_signer_leaves](../src/SignPadsLaunch.lean) exposes the
leaf return at PC `0x5818`, reached after 31,165,291 instructions,
88,986,556 cycles and 380,723 HASH blocks. The [first tip](../src/HT3FirstEntry2752.lean)
preserves the saved tree index and the packet word at `0x2008`.
Both are zero. The two memory ranges around the installed heap
preserve the [executed leaf outputs](HT3Coeff2752.md) into the
first parent seek.

[Route.leafFrames](../src/HT3RouteMarksFrame.lean) proves that each
recorded heap write is inside the frame table. The triples, saved
words and both mark arrays survive through the seek at 516, the two
sides of the comparison and the following seek. At each of these
boundaries [LeafValues](../src/HT3RouteMarksState.lean) identifies
the 389,340 split records with the ideal chain values and the
412 exported triples with the ordered scan inputs. `LeafValues.visit`
pairs a record with its actual earlier register store.

## Remaining traversal

`Signer64.extend` carries every store witness through a later run
that preserves the bank from the exit.
[Signer64.callerStates](HT3Workspace2752.md) carries the caller workspace,
path padding and packer words through both exits. Further steps can use
`CallerState.move` with their stack and memory preservation.
[LeafValues.disclose](../src/HT3RouteMarksLeaves.lean)
uses a successful ideal cache and opening, the reveal entry conditions
and survival of only the 22 selected marks from the exit. The rest
of the tree traversal and the salt and HT2 searches remain separate.
