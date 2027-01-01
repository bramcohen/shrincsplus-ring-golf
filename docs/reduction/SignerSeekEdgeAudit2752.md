# Second source audit of the owner seek and tip edges

RA-20, CERT.8.2.4.1 at `446e5739a3`. The declarations are
`Alias29.U2752.LogCap.OwnerWalk.edge_seek` and `edge_tip` in
`SignLogCapWalkEdgeSeekTip2752`. Both are **SOUND as the local
contracts stated in the pinned source**. They return an
`Edge q (Returned …) (LiveAt …) b u` at the supplied live state.
The physical row, retained entry data, register shape, cut and
budget invariants are proof premises.

## Seek edge

The seek cut supplies the stack, all rows, PC and row pointer.
The stack is at depth `depth + 1`; its top waiting frame supplies
the supplier-row bounds used by the machine dispatcher. The proof
covers the dispatcher exit and all live branches.

| Outcome | Local continuation | Ordinary spend and reserve check |
| --- | --- | --- |
| Dispatcher miss | `Returned` via the saved retry state and stack | The terminal lemma uses the eight-cycle window. The seek reserve alone has offset 51. |
| Live leaf | `.tip r depth` | Six cycles, the exact drop from offset 51 to 45 at the same depth. |
| Idle internal row | `.seek (supplier r step) (depth + 1)` | Eighteen cycles. Strictly internal row and the stack power equation give room to increase depth. The reserve drops by 64. |
| Pending internal row | `.scan r depth step off (partnerWord h r step off)` | Fifteen cycles, the exact drop from offset 51 to 36 at the same depth. |

The two internal cases use their complete paid window starting from
the original state. In particular the proof does not add the
dispatch witness a second time to those windows. The idle case
pushes the waiting frame. The pending case retains the previous stack
and records the matched parent/source and peer rows with the
computed partner address. In each live case the named preservation
facts give physical, retained and register invariants on the actual
successor. The account and usage are unchanged, so `spend_plain`
only deducts the stated ordinary charge. The continuation uses
`ok_least` at its reserve. The plain edge has positive fuel and zero
compression blocks, as required by `edge_of_leg`.

## Tip edge

The tip branch has two additional premises at the fixed entry
state `t₀`: `Signer.Scan.Stores.Menu.Table t₀` and
`∀ k < 2, Signer.MenuMiss.degree t₀ k ≤ 7`. They are supplied
to `physicalEntry` and the leaf supplier explicitly. This does
not derive either premise from `LiveAt` at the current state.

The leaf supplier preserves the protected regions and updates the
tip row. The proof transports both head lists below the affected row,
bumps only that row's account within capacity, and restores the
retained and register facts. The remaining stack and waiting-frame
control give the `.back pr depth pstep` cut. `usage_bump_tip`
checks the changed usage, and `spend_menu` pays
`7 * a.c r + 1838` ordinary cycles using the potential change.
The menu ticket accounts for 49 compression blocks. The result
is positive-fuel continuation at the least budget for the new cut.

This verdict concerns the pinned `LiveAt` version. It does not
identify it with a later witness using `LivePlus`, or prove that
the initial installed state supplies the tip premises. Both
declarations have axiom prints. Kernel and VM output were not
checked in this audit.
