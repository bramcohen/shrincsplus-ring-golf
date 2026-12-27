# From signer entry to an issued opening at 2,752 bytes

Paper proof. Sections 4–6 were refereed on 27 December for their
uses in the machine reader argument. The prefix statements below
make explicit the cases of an interrupted HT3 call and an interrupted
paid visit.

Use [the three images](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/Images2752.lean#L13-L16)
at `f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1`. PCs are hexadecimal,
except in links or quotations of decimal Lean statements. Memory
addresses are decimal unless prefixed with `0x`. Intervals exclude
their right endpoints. A request means its **full input before the
answer write**. The answers come from one fixed table h, with no
assumption about distinct outputs.

The sign image in [Lower inputs](Uniform2754WorkerThreeLowerInputs.md)
and [Upper inputs](Uniform2754WorkerThreeUpperInputs.md) at
`a37ff80d8f24f108da3adcf070232593c1848c4c`, in the Lean check
in [Ring and owner trace](Uniform2754WorkerThreeRingTrace.md) at
`94ce68bda637bea066149b6cd698f8e7364dab71`, and here is identical.
At each revision `git rev-parse "$rev":src/SignImage2752.lean`
gives `d1b338b018c6a1666395e55ab2b09f66dbd44441`. This compares
the entire source, including data, at the three pins.

The [submission](https://github.com/bramcohen/shrincsplus-ring-golf/blob/50207d911d0311835dc8368b9cc2bb9da514bcd1/src/Images2752.lean#L13-L16) at
`50207d911d0311835dc8368b9cc2bb9da514bcd1` still uses the same images.
The Git blobs at this revision and at `f2c0aeec` agree for
[key generation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/50207d911d0311835dc8368b9cc2bb9da514bcd1/src/KeygenImage2752.lean#L10-L16)
(`7952c73eee8409f8361608a3d391a43b5a166dea`), signing
(`d1b338b018c6a1666395e55ab2b09f66dbd44441`) and verification
(`0a985c12abeaf40a9a5dc7c49b347c1fa3075ba8`). The 363 local
source files reached from `Images2752` by following imports under
`src`, including that module itself, also agree. The toolchain
and package lock file are unchanged.

## 1. Successful issues

Fix sk and m. Let z be the [actual loaded state](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/ShrincsGolf/Programs.lean#L34-L58)
and suppose [the sign run](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/ShrincsGolf/Programs.lean#L69-L79)
on them returns `some b` at h. Then the following hold.

1. The top used on this execution is the selected HT3 tree.
   The key generator on sk at h returns the key of its ordered
   pair. Its tree requests in execution order equal the signer's
   HT3 requests, including those outside the selected tree.
2. There is a last paid visit, at a scan index `i < 2^25`.
   Its salt is `t=(h(seed z).toNat+i) mod 2^92` and its answer
   is `A=h(msg t m)`. It passes the actual token and history
   tests. Its place, profile, owner, route and cuts come from A.
   The scan history used here consists exactly of the preceding
   paid misses of this invocation, newest first. It has length
   at most 25.
3. At this visit the signer has the operands of
   [Lower inputs §4](Uniform2754WorkerThreeLowerInputs.md#4-replay-at-fixed-p).
   In particular the carry at the owner launch is already fixed
   by the selected HT0 path. The issued bytes are the successful
   pack of this visit's salt, marks, nonces and opposite values in
   [Signer slots](Uniform2754WorkerThreeSignerSlots.md).
4. Across **any list** of such issues for the same sk,h, the
   examined selection histories and selected trees agree at each
   common tree address in §6, including the owner tree at a common
   p. Each issue discloses its own path and cuts there.

These implications use the local paper proofs in
[Selection](Uniform2754WorkerThreeSelection.md),
[Upper inputs](Uniform2754WorkerThreeUpperInputs.md),
Lower inputs and Signer slots. Below we establish their entry
conditions, including what survives earlier failures. They apply
to the order of the machine's calls. They make no assertion about
the distribution of h. The image uses the 5713 cutoff in its coordinate decoder.
Nothing here prices an invocation in expectation or proves
that every signing attempt succeeds.

Both output lemmas below have layout hypotheses. For this
[submission](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/Admission2752.lean#L10-L23) the offsets of
the secret, message, public key and signature are respectively
0,48,32,80. This gives `layout.signature = 80` here and
`layout.publicKey = 32` in §2.2 by definition.

Use [`run_sign_output_eq_some_iff_80`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignRunResult.lean#L22-L30).
We have a finite successful [execution](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/ShrincsGolf/Riscv.lean#L201-L222)
and b is its buffer at 80. Follow the actual instructions, cutting
at the entries and returns below. Whenever a lemma gives an exact
segment from a reached state, the execution must follow it until
its end, a halt or fuel exhaustion, by determinism of fetch, the
ordinary step and `writeHash` at h. Exhaustion and a failure halt
cannot be the last step here. This lets one use a proof with
arbitrary remaining fuel after a segment without assuming a
successful continuation on every input.

The following partition also checks which exit is possible. There
are 35 ECALL sites. Two are `11a0,1268` in seed and scan. Four
are in the draw routines, 18 in the four HT routines (4,5,5,4),
three in the ring, three in the menu and three in owner search.
At these 33 sites the port invariants below give x5=0, x11=64,
an aligned request of 64 bytes and an aligned destination of 32
bytes, within memory. The other two are `1374` and `74bc` with
x5=1 and x10 respectively 1 and 0. Branch and link destinations
are those of the active routine. In particular only the pack
continuation can reach the success halt.

## 2. A common top and the key

### 2.1 Returning from HT3

[`start`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignEntry2752.lean#L39-L81) gives the four entry
instructions, PC `5808`, x1=`1010`, x2=`0x18d0` and x11=0.
The 32 bytes of sk are at 0, m at 48, and the 40960 ROM bytes
at `0xff6000`. All the working memory used below starts at zero.

Use [the wrapper](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/ht3_image_2752.py#L906-L934).
It saves the link and tree number at `0xb2000` and `0xb2008`
before calling leaves. The group inputs in Upper inputs §§2–3
now come from the key words at 16,24, tree zero and the loop
indices. HT3 needs no requested leaf. That proof gives the
three ordered endpoints at stride 72 for every leaf, each
below `131·2^121 < 2^129`. It also gives **all** the saved
marks at the two strides 16 and 4.

Here is the frame for this call. Include both branches of a
comparison and all visits to the second pass.

| Data written | Containing byte interval |
|---|---|
| Request and reply | `[0x2000,0x2060)` |
| Group replies, coefficients, column ends | `[0x4000,0x41a0)`, `[0x5000,0x5258)`, `[0x6000,0x6210)` |
| HT3 triples, frames, control and entries | `[0x80000,0x4d7210)` |
| Marks including the separate bit | `[0x830000,0xe20dc0)` and `[0xe40000,0xfbc370)` |

The first two lines follow by counting 13 answers, 25 coefficients
and 22 ends at strides 32,24,24. The last uses `412·945` marks.
For the third line use [the frame layout](Uniform2754WorkerThreeSelection.md#2-layout-and-registers)
and the append and filter induction, with HT3 offering locally.
Section 4 below explains the prefix form of this induction.
In particular the competing phase-two appends are included in
the bound. The link survives until `5dfc`. These instructions
preserve x2.

On a return, [the no-callback case](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/ht3_image_2752.py#L855-L903)
gives zero or one in x10. A [miss](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignEntry2752.lean#L99-L121)
leads to `136c`. On our run we therefore have a success.
By Selection §5, x17,x18 point to the selected children and
each internal record supplies both ordered child links.
The actual nodes are below N=`131·2^120` by the projection at
each append. Call the ordered values Y₀,Y₁.

For every `2≤j<824`, [`source`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignSaveTop.lean#L212-L230)
selects exactly this record by induction on j. The base is the
returned pair. The step uses the two unsigned 32-bit pointers
in the word at offset 16 of the record at `j/2`. The entry
array starts at `0xc0000` and ends by `0x4d7210`, with base
increments `72c` and entry stride 32. Hence each address is
8-aligned, at least `0x80000`, and even 32 bytes there fit.
This proves [`Source`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignSaveTopStep.lean#L17-L25).

### 2.2 Comparison with key generation

This comparison is with the **actual** key image. Its
[entry](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/KeygenImageChecks.lean#L29-L44) takes eight
instructions to `1148`. The [arguments](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/KeygenEntry2752.lean#L132-L149)
give x11=0, x1=`1020`, the same key and zero work space.
There can be differences in x2, x10 and x12–x16.
[Entry.other](https://github.com/bramcohen/shrincsplus-ring-golf/blob/27432a7b26b9420f273042dc172511eec85b27ba/src/KeygenEntryOther2752.lean#L72-L101)
gives zero in every register outside the nine arguments
after those eight steps. The signing entry gives zero off
x1 and x2. The key image has no embedded data.

Write K for the 632 instructions at `[1148,1b28)`, S for
the 645 at `[5808,621c)`. Match a K instruction at u to
the S instruction at

    u − 0x1148 + 0x5808 + 32 [u ≥ 0x183c] + 20 [u ≥ 0x18b4].

On transfer **to** u use strict inequalities, so the two
additional blocks run before the corresponding instructions.
[Compare the code words](scripts/Uniform2754WorkerThreeSignerVisit.py)
by advancing two cursors, skipping exactly those blocks on S.
Of 632 pairs, 626 have equal words. For the other six the
operation and registers are equal. Their targets are as follows.

| K site | Next K on transfer | S site | Next S on transfer |
|---|---|---|---|
| `1814` | `1a70` | `5ed4` | `6164` |
| `1878` | `1a70` | `5f58` | `6164` |
| `19e4` | `18b4` | `60d8` | `5f94` |
| `1a08` | `1844` | `60fc` | `5f24` |
| `1a60` | `183c` | `6154` | `5efc` |
| `1a68` | `1760` | `615c` | `5e20` |

The same target rule holds for the other 100 direct transfers,
including the leaf call. This is obtained by adding each
sign-extended B or J displacement to its PC. Fall-through uses
the ordinary increment by four. The four indirect jumps at
`5e00,6160,6200,6218` are returns, respectively from the tree,
the leaves and the two exits of multiply-add. The last two
use the current x31 given by the first two calls in the table.
The leaf link in x1 is set at `5814`. The outer link is saved at
`580c` and read at `5dfc`. By the layout this word is used
only for the return. In particular the other accesses through
x3 after the leaf return are at `5820,5834` with offsets 16,8.
Precisely, on `[5818,5e04)` the instructions using or setting
x3 are the reload of `0xb2000` at `5818`, a 32-bit store of x8
at offset 16, a 64-bit load of x8 at offset 8 and the 64-bit
load of x1 at offset zero. The leaf routine's own x3 starts
at `0x80000` and is no longer live at `5818`.

The complete writes to x1 in S are the JAL at `5814`
and the load at `5dfc`. Those to x31 are the load and
increment at `5d14,5d28` and the JALs at `5ed4,5f58`.
Thus neither path through multiply-add can change x31
before its JALR, and nothing in leaves, including these
calls, changes x1 before the leaf JALR. The four returns
use zero displacement and write x0. The words are `00008067`
at K/S pairs `1740/5e00`, `1a6c/6160` and `000f8067` at
`1b0c/6200`, `1b24/6218`. Each live link is 4-aligned. Clearing bit zero leaves the paired continuation
unchanged. The outer JALR goes to the two distinct callers.

#### Common loads

Here are **all 100** load sites grouped by use. PCs are
hexadecimal in S. Offsets and sizes are decimal bytes.
`a…b` lists offsets at the indicated load stride. A range
of PCs includes only loads through the named register in
that range. [The check](scripts/Uniform2754WorkerThreeSignerVisit.py)
lists the individual PC, register, width and displacement
and checks that removing the groups exhausts the loads
without repetition. The 13 extra instructions contain no load.

| Use | Base and sites | Offsets (size) | Count |
|---|---|---|---:|
| Secret | x0 at `5e48,5e50` | 16,24 (8) | 2 |
| Control | x3 at `5834,5dfc` | 8,0 (8) | 2 |
| HASH reply | x12 at `5c04–5c0c,60b0–60b8` | 0…16 (8) | 6 |
| Group limb | x28 at `5ed0` | 0 (4) | 1 |
| Coefficient | x30 at `5f4c–5f54` | 0…16 (8) | 3 |
| Folded ends | x22 at `6044–6078` | 0…40 (8) | 6 |
| Final ends | x28 at `6100–6140` | 456…520 (8) | 9 |
| Triple | x8 at `5b60–5ba8` | 0…64 (8) | 9 |
| Current frame | x4 throughout | 0,4,8,16,20,24,28,40,44,48,52,56 (4) and 32 (8) | 28 |
| Related frames | x8 at `5a98–5b1c`, x9 at `5a9c–5c44` | 0,44 (4), also 12 (4) via x9 | 10 |
| Two child frames | x28 at `5d08–5d18` | 48,52,112,116 (4) | 4 |
| Old child links, twin flag | x8 at `5d48,5d50`, x14 at `5da0` | 16,20 and 28 (4) | 3 |
| Partner, older value and current label | x16 at `5adc,5c78,5c80`, x20 at `5ad4` | 24 (4), 0,8 (8) and 24 (4) | 4 |
| Matched or selected records | x17,x18 throughout | 0,8 (8) and 24 (4) | 10 |
| Output pointers | x8 at `5d98`, x29 at `5d20`, x31 at `5d24` | 0 (4) | 3 |

To justify the bases, use the following induction along
the S trace, with the current load's base already equal in
the two machines by the register argument below.

* [Group extraction](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/ht3_image_2752.py#L284-L320)
  moves x28 down from the end of at most 13 replies in
  4-byte steps, stopping at `0x4000`. The polynomial goes
  down in units of 24 from the end of at most 25 coefficients
  to `0x5000`. Both decrement **before** reading. The
  [fold](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/ht3_image_2752.py#L165-L238) uses x22 = `0x6000` + 24i.
  Rotation gives i in 0,2,…,12, with the partner of 12
  omitted. The exceptional pairs start at 13,15,17.
  The final copy has x28 = `0x6000` and ends at offset 528
  exclusive. All are within the 22 ends of §2.1.
* [Frame initialization](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/ht3_image_2752.py#L465-L551)
  gives x4 = `0x92000` + 64j, 1 ≤ j < 824. Descent follows
  LEFT or its sibling, ascent follows PARENT at a nonroot,
  and the reverse sweep stops at the root. This also accounts
  for x8,x9 as child, sibling or parent. In the combine loop
  x28 points to the **left** child and both children exist.
  All frame reads therefore end by `0x9ee00`. TRIPLE at a
  tip gives x8 = `0x80000` + 72i, 0 ≤ i < 412. A triple ends
  by `0x873e0`.
* By [Selection §§2–4](Uniform2754WorkerThreeSelection.md#2-layout-and-registers)
  a record pointer belongs to the site's list starting at A,
  with two runs of c entries of 32 bytes each. The half-step
  and partner cursor pick live entries. The old-pair and
  twin scans test COMPLETE and the insertion pointer before
  reading. In phase two the left and right cursors and the
  filter cursor read only before USED in the output vector
  starting at A+64c. Its entries point back to records of
  that site. These invariants put both the record and pointer
  loads in `[0xc0000,0x4d7210)`, also on a reused pair.
* The four HASH sites in S are `5bb8,5bfc,5e88,60ac`.
  Each uses 64 bytes at `0x2000`. The group loop writes
  32 bytes per answer from `0x4000`. Its exit restores x12
  to `0x2040` for chains. The tree ports use `0x2040`
  for tip and join replies too. No HASH takes its input
  from any differing word.

Thus the only common load of the saved link at `0xb2000`
is `5dfc`. No load through another base reaches the link.
All loads miss both signing-only mark banks, the message
at [48,80) and the signing ROM. The common writes use the
same frame bounds.
In particular the frame and list ranges leave the entire
control area free. During leaves the stores through x3
advance only in the triple bank.

The [tree entry and step lemmas](https://github.com/bramcohen/shrincsplus-ring-golf/blob/dd5e4e6dd346a347fd1b0731a590d00ce3f376f3/src/SignTreeLink2752.lean#L145-L185)
establish the x3 invariant after the reload and preserve it
up to the return. [link_loads](https://github.com/bramcohen/shrincsplus-ring-golf/blob/dd5e4e6dd346a347fd1b0731a590d00ce3f376f3/src/SignTreeLink2752.lean#L198-L209)
restricts loads through x3 on that interval.
[leaf_load](https://github.com/bramcohen/shrincsplus-ring-golf/blob/dd5e4e6dd346a347fd1b0731a590d00ce3f376f3/src/SignLeafLoads2752.lean#L66-L94)
places leaf loads in the stated frame given `LeafBase`.
The base conditions and the seek and batch arguments above
still need the indicated register bounds.

#### Register induction

Use S addresses for both programs.

* On entry neither program reads x2 in the tree. Before the
  first group request both set x10 to the packet address, x11
  to 64 after saving tree zero and x12 to the group buffer.
  The first extraction clears x13–x15 and loads x16 before
  multiply-add. None of their old values is used.
* On every start of a leaf the [eight extra instructions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/ht3_image_2752.py#L321-L339)
  set x24 and x6 to the two mark destinations. The temporary
  x20 is overwritten by the first product at `6164` before
  any read, since the coefficient count is positive. At each
  mark [five extra instructions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/ht3_image_2752.py#L377-L385)
  write the three limbs to those two banks and advance x24,x6.
  Those writes are outside every input of HT3. After the added
  setup, the only leaf reads of either register occur in these
  two extra blocks or after x6 has been reset at `5e20` for a
  new group. At search initialization x6 is reset at `583c`.
  Search does not read x24.
* The unequal link in x31 can also survive the last multiply.
  Its only later data reads in the tree are in the right list
  loop beginning at `5d18`. The first entry for a left pointer
  passes through `5d14`, loading x31 from the common frame.
  At `5ca8,5cb0` the two tests divert the phase-zero and
  phase-one continuations, respectively. Thus the jump
  `5cb4` to the pointer write at `5d60` followed by a loop
  back to `5d18` occurs only within a phase-two enumeration
  that already had this load. The other returns to `5d18`
  likewise continue that enumeration. The complete list of
  data reads of x31 between the leaf return and tree return
  is `5d1c,5d24,5d28` (test, load, advance). In particular
  `5d34` loops from after the advance and `5d74` via the
  store. The next left pointer at `5d7c` goes to `5d10` and
  must go through `5d14` again or leave the enumeration.
* The shared packet, reply and working ranges of §2.1 start
  equal. All their common stores therefore agree, except the
  saved outer link. The only other reads from outside them
  are of the common secret at 16,24. In particular neither m
  nor the sign ROM is read. Each HASH has equal input and
  equal destination, hence equal reply at h. This proves the
  induction through each branch, including a restart into
  the second pass.

Consequently on the sign prefix the key tree follows the same
search operations and requests. It returns the same status and
selected pair. If T instructions were spent **in S**, the K
body takes at most T − 218. For this bound consider just
the [first column](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/ht3_image_2752.py#L342-L425) of the first leaf.
The leaf call precedes every search. It executes the eight
extra setup instructions at `5efc`. At `5f1c` x9 starts
at zero and remains zero through the coefficient loop.
At `5f74–5f80` x29 starts at zero and x23 is 42−1 = 41.
The five extra stores and increments at `5f94–5fa4`
precede the equality test at `5fa8`. For x29 < 41 this
plain column goes to `6090`, hashes, increments x29 once
at `60d4` and jumps back to `5f94`. Neither x9 nor x23
changes in this loop. At 41 it exits to `60dc` after
saving the last mark. Hence at least 8 + 42·5 = 218
instructions are absent on K, all ordinary steps. All later
insertions only increase the saving.

**HT3 on any two prefixes.** Take any two sign invocations with
the same sk and table h. Their messages may differ. Compare the
parts of S actually executed, up to the shorter prefix or the
first return from S. A prefix stopping before S contributes
no HT3 events. At entry the four instructions of §2.1
give equal PCs and registers. Memory agrees outside the message
interval `[48,80)`. Maintain these equalities one instruction at
a time. All loads above miss that interval, all HASH requests are
in the common packet area, and the frame in §2.1 places every
destination outside the interval. The two sides now both run S,
so the links are equal and the mark setup and stores are paired
instructions too. Thus fetch, branch, register result, every
write and the full request and answer at every HASH agree. This
also compares prefixes ending inside a group or during a mark
copy. It uses no assumption that a return will occur.

In particular, when both calls reach a return from S they have
the same status, and on success the same tree and mark arrays,
including unselected data. For any finite list compare each
HT3 occurrence to one with the longest executed HT3 prefix.
A shorter one contributes just its prefix of that history.
The same reasoning applies to each finite initial list if the
list continues. This is the base case needed in §6.2.

At key return the loaded x12,x13,x15,x16 are the two limbs of
Y₀ and the two limbs of Y₁, in that order. Thus
[`RootPackets.Nodes`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/KeygenRootPackets.lean#L62-L69)
holds. Apply [`finish`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/KeygenImageChecks.lean#L46-L67).
Its [`FinalPath`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/Keygen2752.lean#L19-L36) gives at most
94 ordinary cycles over all four segments. At each HASH the
allowance for the next segment decreases by the ordinary
cycles just used. By [`Steps.le_cycles`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/StepsVerificationPaths.lean#L16-L22)
the number of ordinary instructions in each segment is at
most that segment's ordinary cycles. Thus 94 ordinary steps,
three HASH steps and the final HALT step suffice.

For both keygen and sign [`Submission.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/ShrincsGolf/Programs.lean#L70-L77)
and the [evaluated execution](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/HonestSuccessExec.lean#L12-L16)
start with [`CYCLE_LIMIT`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/ShrincsGolf/Parameters.lean#L52)
equal to `2^36`. The unit of this fuel is one **instruction**.
In [`execute`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/ShrincsGolf/Riscv.lean#L201-L222) an ordinary
step and a HASH step both recurse with one less. The cycle
charges enter the result on return, and HALT needs a positive
step count. Since sign executed the four entry steps and S,

    8 + (T − 218) + 98 ≤ 4 + T ≤ 2^36.

Thus the whole key run through HALT fits. Its [key output](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/KeygenRunResult.lean#L22-L28)
is the actual root result. The ordered requests are the merge
on (Y₀,Y₁), repeat zero on its answer and repeat one on the
second answer. On last answer z′ the result is
`pkRootOf (Y₀,Y₁) z′` by [the three calls](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/KeygenRootPackets.lean#L293-L314)
and [the stores](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/RootPackKeygen.lean#L47-L59).
This implication needs neither an all-table keygen theorem
nor any inference from equality of compressed public keys.

## 3. Induction at the scan

### 3.1 Base

Here is the paper argument connecting the selected record
to the starting state of the setup lemma. Take s immediately
after the return at `5e00`. The outer link of §2.1 gives
`s.pc = 0x1010`. The only success exit went through
`5dd0,5dd4,5dd8,5ddc`, loading from the two selected records
at x17 and x18 in order, and `5de0` set x10 to 1. No further
instruction before s changes those pointers, x10 or the
records. Their first two words are the low and high limbs
of Y₀ and Y₁ from §2.1. In particular
[`chosenPair`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignSelectedSetup.lean#L25-L27) applied to s
gives (Y₀,Y₁) by [`child_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignTopTokens.lean#L20-L32),
since both are below `131·2^120 < 2^128`.
Now [`selected`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignEntry2752.lean#L97-L103) takes exactly
one ordinary step to `s.setPC 0x1018`, preserving all registers
and memory. Thus the actual run reaches the PC used below.

Take [`Chosen`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignSelectedSetup.lean#L25-L37) with
mark defined from (Y₀,Y₁) by [the two tokens](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignTopTokens.lean#L22-L55).
The state register and source bounds are §2.1. The equality
of marks is by choice and the identification of the pair at
return. The required frame consists of
[`StartupWord`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignFirstScan.lean#L26-L48) and
`[0x10000,0x40000)`. More explicitly the words at 0,8,
48,56,64,72, the two counters, both history arrays and ROM
all miss the writes in §2.1, as do the count banks. This
proves the frame from the loaded state.

Follow [`Chosen.run_counts`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignSelectedSetup.lean#L71-L115)
and [`Chosen.execute`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignSelectedSetup.lean#L138-L154)
on that same run. The latter gives, at the first scan,

    Live z h mark (savedHistory z h) (2^25) 26 ([], fun _ => 0).

Retain the extra memory conclusions along the way. They will be
part of the induction, since the `Live` predicate alone does not
specify everything used at a paid visit.

* The copy of Signer slots §2 puts the 822 records and their
  relocated links at `0x50000+32j`, `2≤j<824`. The splits give
  both tokens and **both quotients** in `[4992,5040)`. In
  particular for a picked place with row x the mark is

      (floor(Y_(1−[x≥256]) / 2^19) / 5) mod 75723

  with integer division. These are the words at 5000 for x<256,
  4992 otherwise, as required by
  [`TargetReady`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignGateTarget.lean#L43-L54).
* The count and narrowing loops of
  [Upper inputs §4](Uniform2754WorkerThreeUpperInputs.md#4-building-and-reading-the-count-tables)
  use zero banks and establish both complete tables, their
  padding and the special width-42 first column row. All
  these stores lie in `[0x10000,0x40000)`.
* [The seed call](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignSeed2752.lean#L38-L78)
  uses tag 2, the low two key words, m and zero padding. Its
  only writes outside `[4096,4192)` are the low 64 and next
  28 bits of the answer at `0x18e0,0x18e8`. The
  [header reload](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/sign_image_2752.py#L167-L190)
  writes just the tag, message and padding in that packet.
  In particular the other two key words at 16,24 are intact.
* None of these operations writes the HT3 marks, spare field
  limbs or bitmap cells. The resulting saved tree has both
  links at each internal record. The ROM halfwords including
  the HT3 path row survive.

### 3.2 Hypothesis and one answer

Index the reached scan entries at `1238` from zero, counting
**every** digest query. Put `I=2^25`. At entry i, with r paid
misses so far, require

    0 ≤ i < I,    0 ≤ r < 26,
    Live z h mark (savedHistory z h) (I−i) (26−r) (fs,tape) s.

Here fs is exactly the list of those r misses in reverse time
order, each with its place and stage. The first i tape answers
are the actual replies to the successive salt requests. The
extra data of §3.1 are still in place, including the same top
and both tables. More precisely retain the key, m, ROM, saved
records, tokens, quotients, seed words, count banks and HT3
marks. The bitmap contents now mean fs. We make **no** demand
that the request scratch elsewhere, old lower trees, PAD, digit
buffer, cursor or signature already contain data for this visit.
The current scan index is in x25. The word at `0x18d0` need only
be current when a paid retry reloads it.

For the step write `I−i=n+1` and `26−r=k+1`. The
[`Live` fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignGatePaid.lean#L21-L35)
give the readiness predicates, paid count r and tape prefix.
The saved history gives [`records_saved`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryRetry.lean#L51-L81),
so in particular we have the bitmap invariant and the limits
for the coordinate procedure. The message in z is the loaded m.
Use [the salt arithmetic](Uniform2754WorkerThreeSignerSlots.md#3-a-paid-digest-and-its-profile)
and [`Ready.segment`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignGateRoute.lean#L70-L83)
at the actual answer. There is one HASH at `1268`. The request
is `msg t m` for `t=(h(seed z).toNat+i) mod 2^92`, even across
a limb carry or period wrap. Denote the 256-bit answer by A.
The two salt words at 4104,4112 and the answer at 4160 through
4191 are the only memory changes. For each continuing case
write A at tape index i. No later index was needed.

1. If `Digest.pick mark A = none` the branch is to `1364`.
   Increment x25 to i+1. If n=0 the unsigned test at `1368`
   fails, entering reject. Otherwise we return to `1238`.
   [`Live.more`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignGatePaid.lean#L38-L66) gives the next
   state with r,fs unchanged and one more tape answer. This
   argument uses the actual [skip steps](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignGatePaid.lean#L101-L122),
   without an assumption about a paid visit's price.
2. On `some P`, the jump at `1360` enters `1378` with the
   reply frame above. Apply [`Live.history`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryPath.lean#L98-L138).
   Coordinates return to `137c` which increments x25 once.
   The [exclusion test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/Uniform2752DigestRates.lean#L14-L35)
   uses row lf₃ and pair (lf₂,lf₃) of P. Its addresses and
   bit are

       u = 0x58000 + lf₃
       v = 0x59000 + 64·lf₃ + floor(lf₂/8)
       w = 1 << (lf₂ mod 8).

   By [`Bitmap.inv`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryBitmap.lean#L59-L79) a
   nonzero byte at u means an earlier `third` miss in this row.
   A set bit w at v means an earlier `second` miss in this
   pair. Neither `first` nor `owner` excludes a place. A hit
   goes to `1220` with x2,x3,x4,x8,x9,x26,x27,x31 preserved.
   Apply [`Advanced`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryPath.lean#L26-L37)
   at that state t. It gives x25 equal to `i+1=2^25−n` and
   the stable registers. Its `outside` consequence gives
   exactly the required memory equalities. Use
   [`Live.markedSkip`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignReject.lean#L144-L159).
   The [seven steps](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignReject.lean#L68-L90)
   reload x28–x30 and test at `1368`, with no memory store.
   For n>0 [`Live.markedNext`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignReject.lean#L115-L142)
   gives the live state at `1238` with r,fs unchanged and A
   added to the tape. For n=0 we reach `136c`. Applying
   `Live.more` directly at t would miss the register reload.
3. Otherwise the history step gives
   `Digest.select mark fs A = some P` and `Paying` at `13c0`.
   Its arguments include x12,x13,x16 and x18,x19,x20=u,v,w.
   Apply [`Live.attached`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryAttached.lean#L198-L256).
   The 310 steps to `1b48` give the following state. Take
   `B=0x18d0` and `f(j)=0x70000+24j`.

   | Address | Content at `1b48` |
   |---|---|
   | B, B+8 | i+1 and r+1 |
   | B+48, B+56 | profile and f(180) |
   | B+64, B+72, B+80 | u,v,w |
   | f(0), f(0)+8 | the two limbs of t |
   | 4320, 4328 through 4352 | packed p of P and lf₀, lf₁, lf₂, lf₃ |
   | 4360,4368,4376 | route, requested owner o and height d |
   | 5120 through 5166 | 47 bytes of cuts |

   In this table [`Decoded`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryAttached.lean#L118-L127)
   gives p, the four leaves, profile and cursor. The last two
   rows are a paper proof. The frame in `Live.attached`
   permits these writes via `Fields.Outside`. To determine
   their values use
   [Signer slots §3](Uniform2754WorkerThreeSignerSlots.md#3-a-paid-digest-and-its-profile).
   The stores through `177c` put `raw / 2^35` at 4360, the
   low d bits of `raw / 2^29` at 4368 and
   `6−[lf₁<960]−[lf₃<312]` at 4376. The remaining decoder
   stores put exactly D₀,…,D₄₆ at consecutive bytes starting
   at 5120. The return through `13f8` stores the profile and
   cursor outside both intervals. By
   [Upper inputs §6](Uniform2754WorkerThreeUpperInputs.md#6-repeated-visits)
   the four leaf bounds in order are 512,992,512,412.
   Thus `p<412·2^28` and `4≤d≤6`. With
   a=`[lf₁≥960]`, b′=`[lf₃≥312]`, the profile is `a+2b′`,
   d=`4+a+b′` and `o<2^d`. By the
   [write set](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryAttached.lean#L26-L56)
   and the explicit digit stores, the additional data and
   both history arrays survive. The next step is §4.

## 4. A paid interval, including misses

### 4.1 What a tree may change

We need a frame through a prefix **before** knowing the result.
We use the selected pointers of Selection §1 only
after the return. For the frame use the following induction
from its §§2–5, on steps within one invocation.

At initialization the link and tree number are saved, and the
nonroot frame of cap c has END=START, USED=OUT. Its storage
begins at A and ends by A+72c. In the first pass an append
has been preceded by END<LIMIT=A+32c. While suspended for a
child, the parent frame's END did not change. The two
alternating counts at STEP=2j+e are j+e on the left and j on
the right before reading child e. After its entry, CUR resumes
in the already present partner prefix, possibly at its exclusive
end. A child reaching its limit transfers to the full handler
without a new entry. The unfinished frame retains its earlier
lists.
A twin update is inside an earlier entry. A root offer writes no
new entry at the root.

On completion in descending heap order, the supplying and
partner reads use the two bounds at COMPLETE, with the old
prefix still present. A first list still has length at most c.
At a join in phase two, let u′ be the number of pointers
written before the current candidate. A pointer is written
only with u′<c. Indeed after each write the test against STOP
allows another only while USED<OUT+4c. A reuse keeps END,
and every new append contributes a pointer. The new record
therefore begins no later than A+32(c+u′) and ends by
A+64c=OUT. Both children are from completed lists. A tip copies
at most c pointers. Filtering writes no farther than its read
cursor. In particular neither an empty usable list nor a
last match can overflow the reserved space. These bounds
apply before any decision at the root, including the duplicate
test following an accepting callback.

In each case the port and memory conditions for the next local
operation follow as follows.

* The HT leaf routine uses the low scratch of §2.1, at most
  992 triples ending by `0x91700`, and marks for its own
  layer only. For HT0, HT1, HT2 the [three mark ranges](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/sign_image_2752.py#L556-L578)
  begin at `0x800000,0x810000,0x820000` and end at
  `0x806a50,0x8158b0,0x826a50`. They contain respectively
  1134,946,1134 complete labels for the requested leaf.
  Other leaves do not advance the named leaf's mark bank.
  The HT frame array starts at `0x92000` and ends by
  `0xb1000`. Control starts at `0xb2000`, the list region
  at `0xc0000` and the largest end over all four HT choices
  is `0x7b8880`. Owner search instead uses control at
  `0x100000`, frames starting at `0x101000` and lists from
  `0x104000` ending by `0x4e7850`. In either case these
  writes miss all mark banks.
* In search the packet and ordinary reply are at 8192,8256.
  A leaf call and the setup of the ports initialize the data
  needed on entry to search. In particular the saved tree
  number is put back in word 1. Every continuing offer sets
  the ports again. A callback reads the complete ordered pair,
  the location of the **next higher** leaf, its tree number,
  the current carry and the count data. It writes within
  `[0x4000,0x4060)`, `[0x42000,0x420b0)` and the word at
  B+40. The old group replies in the first interval are dead.
  Its refusal count is reset to zero on launch, lies in 0–13
  on entry and can reach 14 only on the stop exit, by
  [Upper inputs §5](Uniform2754WorkerThreeUpperInputs.md#5-the-callback).
* The [caller](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/ht3_image_2752.py#L854-L904)
  stores the required registers in offsets 24 through 104 of
  control, restores them and looks at x10. The total-offer
  counter at offset 16 was decremented only after a nonzero
  test. The status 4 propagates, 0 continues or leads to a
  miss, and 1 leads to selection or to a duplicate miss.
  There is no later offer in the last case. HT3 needs no
  callback or refusal data. The owner tip uses the menu
  frame verified in §4.3.
* Control, frames and list ranges are **reusable**. The
  wrapper writes both saved words and the counter before
  using them. Initialization writes each first END, OUT,
  USED, STEP and CUR. COMPLETE is consumed only after
  completion. At each new entry the value, links, label
  and initial duplicate status are written afresh. Later
  reads refer only to such entries. In particular expired
  contents of a prior invocation cannot supply a pointer
  in this one.

This proves the frame for arbitrary completed invocations,
including those that miss. An interrupted prefix that cannot
return supplies no continuation to the caller. The callback
and menu cases used in this induction need their own entry
data. We give those now in invocation order.

### 4.2 Top path and the three lower HT calls

[`Children`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHT3Top.lean#L20-L25) follows from the
relocated links of §3. The [path halfwords](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/sign_image_2752.py#L546-L553)
at `0xffb360` are 0,256,128,56,32,16,16,1 in order.
[`Table`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHT3Walk.lean#L19-L23) starts at
`0xffb362`, so its seven entries are positive.
Thus [`Live.to_ht2`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryToHT2.lean#L46-L60)
has all its inputs. It gives [the first launch state](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHT3Path.lean#L46-L61),
including the opposite quotient, nonce, carry, cursor, zero
refusal count and actual HT2 index.

Use the following table of call boundaries. Return is the saved
link. Miss is the branch destination for x10=0. On 4 the
destination in every row is `136c`. On 1 the next local proof
starts at Path. These are the [three HT dispatches](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignAttachedResult.lean#L21-L53)
with [`dispatch`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignAttachedResult.lean#L99-L106)
and the [owner dispatches](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/sign_image_2752.py#L886-L906).

| Tree | JAL | Entry | Return | Miss | Path | Draw checked in tree |
|---|---|---|---|---|---|---|
| HT2 | `1c84` | `4d18` | `1c88` | `142c` | `1c9c` | HT3 |
| HT1 | `1e0c` | `41ec` | `1e10` | `143c` | `1e24` | HT2 |
| HT0 | `1f70` | `3748` | `1f74` | `1450` | `1f88` | HT1 |
| Owner 4 | `718c` | `74c0` | `7190` | `1450` | `71a4` | HT0 |
| Owner 5 | `7244` | `7c28` | `7248` | `1450` | `725c` | HT0 |
| Owner 6 | `72fc` | `840c` | `7300` | `1450` | `7314` | HT0 |

For l=2,1,0 in order, maintain that path(l+1) has put the
remainder of its opposite tip modulo C_(l+1) at B+32. The
higher marks for the requested leaf are present. All previously
written fields of this visit are intact and the cursor is just
below the already used suffix in the sense that the next
ordinary field address is cursor minus 24. The locations,
profile, lower cuts, salt, counters and saved history words
are still the paid values of §3.2. This holds for l=2 by
the top path and the disjoint writes of Signer slots §4.

At this [launch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/sign_image_2752.py#L632-L649)
the reset is at B+40. The shift of p is by 28,19,9 respectively.
The indicated leaf and tree, the seed at 16,24, ROM and x2
therefore suffice for Upper inputs §§2–3 to give all new
triples and the named marks. At each callback the input
carry is in range by divmod and its value is preserved by
§4.1. The count banks and higher leaf data are still live.
Thus all decisions of Upper inputs §5 are available at the
time of use. This supplies the remaining HT premises of
Selection.

On a miss use §5 below. On success take the selected pointers
from Selection §5. HT1 and HT2 tips have range `[0,N/2)` by
their final projection with 119 low bits. The other HT tips
and all internal labels have range `[0,N)`. At each descent
the two children read by the next step are in that selected
tree. Their low 120-bit residues agree at the matching
modulus. Hence [the path proof](Uniform2754WorkerThreeSignerSlots.md#4-opposite-siblings)
applies, writing the next ordinary fields, nonce and opposite
tip quotient. It sets the next carry to the corresponding
remainder modulo C_l.

The just accepted vector is for l+1. The path stores miss
the digits. [The reveal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/generators/sign_image_2752.py#L581-L630)
now copies marks from the l+1 bank using these very digits
and stores only in the fields for l+1. In particular the
extra high word on HT3 comes from the same leaf and mark
index. This establishes the induction for the next launch.
After l=0 the carry for the owner search is present and
reveal(1) has run. No owner decision was used to obtain this
carry.

### 4.3 Ring and owner

At `69cc` we have x2=B, the location and cuts, the original
key words at 16,24, the saved path cursor and HT0 target.
The 46 ROM bytes at [`capAt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignStoreRingRecord.lean#L12-L16)
are four 7s, four 6s, twenty-four 8s, twelve 7s, 11 and 13.
The first 45 are [`cap`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/Uniform2754CallsTrace.lean#L73-L78)
and give [`Caps`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignRingToMenu.lean#L21-L23).
Here use [`to_menu_storage`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/804ba7fb940f52f4990ee3dd9a1c668be421363f/src/SignRingToMenu.lean#L71-L139)
at `804ba7fb940f52f4990ee3dd9a1c668be421363f`, with the
same image and layout. Its height hypotheses follow from
the paper calculation at `1b48` and preservation in §4.2.
It supplies `MenuReady` at `6d8c`, preservation on
`[4192,5184)` and the 46 metadata records. Its `Storage`
frame also preserves the count banks in `[0x10000,0x40000)`,
the saved records in `[0x50040,0x56700)` and ROM.

Survival of the high HT mark banks is a separate paper
step. By [Lower inputs §§2.1–2.4](Uniform2754WorkerThreeLowerInputs.md#24-the-words-read-on-entry-to-owners)
all 44 ordinary store sites and all three HASH destinations
through the clear write below `0x100000`. The high banks
start at `0x800000` or above by Upper inputs §2. This
preserves the current HT0 marks and the HT3 marks needed
on any retry. The values of the new lower marks use the
same row induction in Lower inputs.

In particular F1 and F4–F47 receive the guard and row marks,
the 46 records at 5184 hold the two sites, bit, cap and cut,
and `8·2^d` endpoints are copied to `[0x44000,0x48000)`.
At `6d8c–6d94` form the endpoints of the clear loop. The
store is `sd x0,56(x6)` at `6d98`. Then `6d9c` advances x6 by 64
and `6da0` branches back to `6d98`. By last use the former row
buffers may now be reused. All flags of active records are
cleared, including on a change of d. The packet area at 4096
can lose the old header since we have copied the salt. The
records start **after** both the opposite quotients and the
cut bytes. The fills spare F0, x2 and the fields and saved
words of §4.2, including both bitmap addresses and the mask.

At `7164` reset the refusal count at B+40. Load the preserved
p,d. The height range selects exactly one of the last three
rows in §4.2. The caller has tree number p, the row-two copy,
clear flags, the genuine cuts and HT0 location and target.
Here is the order for the induction **inside** this call.

1. Initialize the owner frames. At the next tip request the
   frame gives z, destination END and index `(END−START)/32`.
   By the first-list bound these indices for z form an increasing
   prefix starting at zero. They are below the tip cap,
   respectively 616,274,211. The second pass at a tip finishes
   this list, with no second sequence of new tip indices.
2. Thus [the cache induction](Uniform2754WorkerThreeLowerInputs.md#32-cache-invariant)
   starts at the clear flags and extends by that one entry.
   The endpoint links and the cut-specific values are present
   before validity is set. Its bank for z is
   `[0x80000+8192z,0x80000+8192(z+1))`, disjoint from
   control, entries and the copy at `0x44000`. The menu saves
   its caller in `[B+88,B+176)` and restores the needed
   registers. Its other writes are to the ports, cache and
   the current destination. They spare B through B+87,
   including the cursor and retry data. The live port
   convention of Selection §2 is restored. The new two words
   and ordered half links supply exactly the next tip of §4.1.
3. At joins use §4.1. On each root offer apply Upper inputs §5
   at layer zero with the unchanged p, lf₀ and HT0 target.
   There is no need to know in advance that the invocation
   will return or which tree it will select. The callback
   preserves completed cache records, the 46 forward records,
   cursor and all higher fields. A continuing offer resumes
   the induction at the next search step.

This establishes the owner frame on both success and miss,
and the actual menu and judge premises throughout the history.
The saved call link at owner control takes us back to the
return in §4.2. After success we can now invoke Selection §5
for the selected records and accepted digit vector.

## 5. Closing the induction and identifying the issue

### 5.1 Miss and retry

Use the zero result in any row of §4.2. In addition to x2=B,
the following words at this point have the values written at
the **current** visit.

    [B] = i+1 = I−n       [B+8] = r+1 = 26−k
    [B+64] = u            [B+72] = v           [B+80] = w.

Indeed inside the interval the only other stores through x2
are to the carry, refusal count, cursor and menu saves in §4.
The other stores in §§3–4 miss all five of these words.
From the entry s of this scan to the failure site we also
have equality on every [`RetryWord`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryRetry.lean#L26-L36)
and [bitmap word](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryBitmap.lean#L18-L50).
This includes the message in its original buffer, the seed
words at B+16,B+24, the two tokens and ROM. The extra frames
of §3.2 still hold. In particular no call used `5008..5039`
as port memory, and all entry and row scratch stayed below
the mark banks.

* HT2 miss enters `142c` and stores the byte one at u.
  This records `(P,third)`.
* HT1 miss enters `143c` and ORs the byte at v with w.
  This records `(P,second)` without clearing any other bit.
* HT0 or owner miss enters `1450` directly, adding
  `(P,first)` or `(P,owner)` to the mathematical history
  with no bitmap change.

The two byte ranges end at `0x58000+412` and `0x5f700`.
The containing-word updates preserve all other bytes. These
are exactly the cases of [`FailureAt`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryRetry.lean#L128-L144).
The count and preservation equalities just proved give **all**
the remaining premises of [`Live.failed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignHistoryRetry.lean#L145-L169).
There is no intervening query on the way back to a scan.

At `1450` the slot test rejects when k=0. Otherwise `145c`
jumps to `11cc`. The [21 instructions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignRejectRetry.lean#L20-L39)
restore both seed registers, x25=i+1, the scan bound and fixed
constants. They rebuild word zero, the four message words
and the padding at 4096. They need no old packet word.
The two salt words will be set by the next scan. At `1220`
restore x28–x30. The unsigned test at `1368` rejects if n=0.
For positive n,k the [resume case](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/src/SignRejectRetry.lean#L178-L199)
yields the next scan with `Live` for n,k, tape extended by A,
and `(P,stage)::fs`. No additional frame word is changed
except the specified byte update. This proves §3.2 by
induction, covering consecutive misses, arbitrary intervening
skips and repeated places. In particular we never assume that
a failed search retained the old packet at 4096.

**There are at most 26 owner launches on any prefix of one sign.**
Count a launch on reaching `7164` with p at 4320, as in
[Nonce risk §5](Uniform2754WorkerThreeNonceRisk.md#5-using-a-first-launch). Each reached scan has
`r < 26` by §3.2. A skipped scan has no launch. A paid visit
stores `r+1` at B+8 before any owner launch. Missing an earlier
tree bypasses the launch. Otherwise the flag clear ends with the
jump from `6da4` to `7164` and §4.3 dispatches one height.
A menu callback or a second pass stays within this invocation
and cannot repeat the reset at `7164`. Its return exits or takes
the failure path above. Hence reaching a later marker requires
a retry, with one more paid miss. The assigned slot numbers
`r+1` at successive markers strictly increase in `1,…,26`.
Stopping at the marker itself, inside the owner routine, on a
failure or before the next scan cannot add a further marker.
The count does not require issuance.

### 5.2 The only issuing branch

The only remaining way to the success halt has the returning
success in all four calls of the paid interval, counting one
owner height. On the owner path the chosen owner lies below
`2^d`. By Signer slots §4 the numbers of ordinary quotient
writes, in execution order from the top path, are

    7−b′, 8, 9−a, 8, 4+a+b′.

They sum to 36. Thus x22=f(144) at `73b4` and the cursor
test succeeds. Each writer decreased the cursor **before**
its store, so no earlier quotient has been touched again.
The selected owner in x17 has two live half links and each
half has two live quarter links. The saved bits at 5188 and
5196 are those of this very route. Apply
[Lower inputs §5](Uniform2754WorkerThreeLowerInputs.md#5-exactly-what-the-opening-sends)
to obtain the two opposite marks and the selected quarter
nonce. Reveal(0) uses the still live layer-zero marks and
the accepted digits. There is no further offer before pack.

For clarity, these are the last writers on the current visit.

| Fields | Last source |
|---|---|
| F0 | Two salt limbs of this paid scan |
| F1, F4–F47 | Ring copies on this route |
| F2,F3,F138 | Opposite half and quarter marks, chosen nonce |
| F48–F68, F69–F90, F91–F111, F112–F133 | Reveals at HT0,HT1,HT2,HT3 |
| F134–F137, F140–F143 | Selected tip nonces and opposite tip quotients |
| F139 | Opposite top quotient |
| F144–F179 | Ordinary quotients, in the reverse of traversal order |

The ranges are disjoint. The 47 lower and 86 upper marks
are full triples. The other fields use one or two limbs.
No earlier visit can reach pack and then retry. Thus even
the spare limbs start at zero and remain zero, since
`[f(0),f(180))` has only these stores before pack on every
visit. Alternatively, success itself forces the unused
limbs to vanish by
[Signer slots §6.3](Uniform2754WorkerThreeSignerSlots.md#63-what-follows-on-success).

Load the profile at B+48. Enter `621c` with x1=`74ac` and
x10=`a+2b′`. A zero return rejects. Otherwise Signer slots
§6 gives the 180 range tests and exactly the split pack of
the listed unsigned fields, at bytes `[80,2832)`. The
success halt leaves those bytes unchanged. This identifies b
and completes the single-invocation assertions.

## 6. Replays across invocations

The scan induction used success only to delete terminating
alternatives. On any reached scan entry in another invocation
the same argument applies to its finite prefix. In particular
if execution at h proceeds into a tree, all its earlier calls
that supplied live data have returned with the stated results.
A previous miss can change which scan index is paid, without
changing the tree inputs at a fixed place. There is no shared
mutable signer memory between distinct sign calls.

Define the suffixes

    σ₀=p,  σ₁=p / 2^9,  σ₂=p / 2^19,
    σ₃=p / 2^28,  σ₄=p / 2^37=0.

For HT l index a history by `(l,σ_(l+1))`, and for owner index
it by p. Record, **within an invocation**, the requests and
answers in order including repeats, the entry creations at
each index with their links, offer results, changes of pass,
reuse, decisions and the final return if reached. For menus
keep endpoint and link data and the hit or miss at each
demand. Omit the copies of marks for particular cuts. For
HT leaves omit the writes that depend on the name of the
leaf whose marks are requested. For the ring keep requests
and endpoints independently of which marks were saved.
Compare histories through the shorter executed sequence,
including calls on the way to an entry, and treat a return
as a final event.

### 6.1 Two occurrences of an address

For HT3 the comparison is §2. For the inductive step at HT l
fix `σ_(l+1)`. This fixes both `σ_(l+2)` and the higher leaf
lf_(l+1), by quotient and remainder. To reach this invocation
both calls obtained a successful higher tree. Its common
history, selected pair and specified path therefore give the
same higher carry. At HT l the following induction does not
read the lower fields of p to determine an offer value.

1. The group requests and the full rows are fixed by the
   common tree number and key. Induct on group, then leaf,
   column and chain index as in Upper inputs §§2–3. The
   different mark stores are outside the inputs to this
   computation. Thus all produced triples agree in order.
2. Start the search with the same empty lists, counters,
   port setup and frames. At the next comparison, any live
   entry is from a previous common append. At a new tip
   or join equal data give equal packets. At a double tip
   include the **first** answer and then the second packet.
   Equality at each call follows from h. Thus residues,
   twin flags, continuation cursors, filters and pointer
   choices stay equal.
3. At a root offer the common ordered entries, higher leaf,
   higher tree and carry give the same packet and target.
   The refusal counts started at zero and the total counters
   started at the same cap. The judge and both changes of
   counters therefore agree. An old digit on a missed gate
   cannot affect the next decision. A hit writes a complete
   vector. Selection restores equal live operands on the
   continuing branch. Otherwise both invocations take the
   same return when run through it, including a veto or 4.

This proves prefix agreement, and equality on two completed
returns, with the selected pointers and the higher accepted
word on success. Fixing σ_l now also fixes this tree's own
requested leaf. Its marks, sibling path, nonce and carry
agree, since they are read from corresponding data. This
proves the next induction premise down to the HT0 carry τ,
before using a single HT0 draw.

For the owner invocation fix p. It determines d and τ. Lower
inputs §2 shows inductively that the two sites selected for
capture on each row and the cuts can change the captures
without changing the common row requests or endpoints.
Consequently both owner searches start with the same row-two
copy and empty flags. Use steps 2 and 3 above with one
additional induction at a menu demand. The common frame and
END determine the same z,i. Earlier live links, flags and
endpoints agree. Each miss uses the same predecessor data,
eight calls and endpoint, and sets the same links and flag.
The words that may disagree in a live record are at offsets
24,32,40 only. [The menu load check](Uniform2754WorkerThreeLowerInputs.md#33-read-ranges-in-the-menu-and-opening)
excludes all three until opening. Thus both halves and the
final tip request agree, supplying the induction back to
selection. On any return, the first-offer rule and the status
transition use [the actual owner caller](Uniform2754WorkerThreeRingTrace.md#34-one-owner-history-at-a-fixed-place).
In particular on success the final offer is the **only** good
offer in this invocation and gives the common layer-zero
digits. The path selected for disclosure can differ with o.

For a truncated computation apply the argument up to each
completed event, advancing past any intervening writes to
private mark storage on the other side. The two executions
need not take equal numbers of instructions to reach that
event. An interruption between the two tip calls, for example,
gives equality of the first call through that point and no
claim of a second completed call. A completed status followed
by another visit to the same tree starts a new history.

**A retry within one sign.** A new invocation at the
same p can follow an owner miss even without starting a
new machine. In that case the memory itself is not fresh.
Use §5.1 to reach the next paid visit and §§3.2 and 4.2
to reach `69cc` again whenever the owner search is
entered. Here is why the comparison in §6.1 starts over.

* By [Lower inputs §§2.2–2.4](Uniform2754WorkerThreeLowerInputs.md#23-transition-to-the-owner-bank)
  each row is produced anew from the seed or the just
  produced higher row. The copy at `6d64` overwrites all
  `8·2^d` live endpoints. The store at `6d98` clears every
  active menu flag, whatever else is in the old record.
  [Lower inputs §§3.2–4](Uniform2754WorkerThreeLowerInputs.md#32-cache-invariant)
  reads no stale payload on a miss. Each link, mark and
  endpoint used on a hit was filled after this clear.
* At `7164` store zero at B+40. Load p and d again. Each
  of `74c0,7c28,840c` puts control at `0x100000`, writes
  the new link and p there and stores `0xb0000+1285=722181`
  at offset 16. Neither budget is inherited. As before a
  return of status 4 at dispatch ends the sign.
* By [Selection §2](Uniform2754WorkerThreeSelection.md#2-layout-and-registers)
  each frame in this active heap is initialized before
  Seek, including STEP=CUR=0, END=START, USED=OUT.
  At Seek the phase and accumulated duplicate flag are
  both zero. No old list entry or pointer is live.
  COMPLETE need not start with a specified value, since
  completion sets it before using it. The bounds in §4.1
  then refer only to appends and completions in this
  invocation.

Thus the same-p argument applies without a fresh loader.
In particular, on one fixed table a completed owner miss
cannot be followed by a successful owner return at p in
the same sign. The intervening scan and any visits at
other places do not change this conclusion.

### 6.2 Induction over the list

Process the invocations in order, and within each process
the visits in their actual order. Use an initially empty
map of the addresses above to longest histories seen so far.
The invariant after each insertion is that every occurrence
at an address is a prefix of its recorded history, and if
one returned, its history including the return is the record.

For the next occurrence, the inputs have already been supplied
by §§2–5 on the current invocation. At a new address install
its history. At an old address compare it with an occurrence
witnessing the recorded history by §6.1. The two agree through
the shorter one. Keep the longer and its witness. If either
has reached a return the other cannot continue beyond that
event. Prefix transitivity gives the invariant for all earlier
occurrences. This proves it at every finite list length. In
particular an address with a successful return cannot also
have a completed miss at the same sk,h.

Thus for every issued entry at p, the selected owner tree
and the HT0 word are properties of **one** examined history at
that address. If there are several issues, each can repeat
the good offer. It is not unique as an occurrence in their
concatenation. The same qualification applies to all higher
levels. A failed or truncated call alone never supplies a
released signature. This reasoning identifies no verifier
request that is outside the examined histories, and does
not assume that a machine or observer has already seen a
particular answer.

**An earlier sign at the issuing place.** Fix the whole table
and key and suppose the previous signs and the current one
issue. An earlier owner launch at the same p must have returned,
since an interrupted or aborting search cannot issue. Its
completed history at p agrees with the current issuing one by
the invariant above, so it returned one. By §5.2 that very
visit issued at p. It cannot be an earlier visit of the current
sign. In a previous sign it is a previous issue at p even if its
cuts differ. This conclusion is pointwise on the actual table.
For the normalized coordinates of
[Changing the base §4.1](Uniform2754WorkerThreeRebase.md#41-equality-through-the-reached-prefix) apply the argument
on the common physical table `h_b`. The two completed searches
there agree in status with the same local `Rₚ`. Any activity
predicate fixed for that block is the same at the two issues.

### 6.3 Many calls, one selected packet

Here is the form for
[Ring and owner trace §3.5](Uniform2754WorkerThreeRingTrace.md#35-what-remains-to-apply-descent).
Fix sk,h,p. Consider a finite chronological list of visits
as in §6.2 in which some owner invocation at p has succeeded.
An issue at p suffices. Choose one such invocation R. Write

    (q₁,a₁), …, (qₙ,aₙ)

for the actual owner offers with answers in R. Use the
common carry τ of §6.1. Say good when the answer passes
`(judgeAll 0 τ).ok`. Then for the **union of all examinations**
at this address the good packet set is the singleton `{qₙ}`.
The selected packet and both children are independent of
the choice of R.

To see this also at earlier times, let kᵢ be the number of
answered offers in invocation i at p. Include an offer when
its HASH returns, even if execution is cut off before the
judge. Set `m₀=0` and `mᵢ=max(mᵢ₋₁,kᵢ)`. For the first i
invocations the following hold.

* The set of examined packet and answer pairs is
  `{(qⱼ,aⱼ) | 1≤j≤mᵢ}`.
* The good packet set is empty for `mᵢ<n` and `{qₙ}` otherwise.
  The number of good **occurrences** is
  `∑_{u=1}^i [kᵤ=n]`.
* Each successful return among them selected the two
  operands in qₙ and the same HT0 word.

Indeed §6.2 makes R the longest history including the terminal
return. Project each prefix to answered offers. This gives
the stated first kᵢ pairs with `kᵢ≤n`, since projection
preserves the prefix relation. In R itself
[the one-invocation proof](Uniform2754WorkerThreeRingTrace.md#34-one-owner-history-at-a-fixed-place)
gives `n≥1`, exactly the last answer good, and the two operands
of the returned pair in that packet. In particular qₙ differs
from every qⱼ with j<n. Otherwise the fixed h would give
aⱼ=aₙ, so the common carry and judge would give a good
answer at j. Every such j had status zero to continue.
This is a contradiction.

The empty list therefore satisfies all three assertions.
At insertion take the union
of the old prefix set with the first kᵢ pairs, obtaining
the prefix set through their maximum. The new list contributes
one good occurrence exactly for `kᵢ=n`. In that case the
packet is qₙ, also if a previous list already contributed
it. A return with success is a completed history and so has
R's final event with its operands and word. This proves the
induction, including the case of an interrupted visit with
all n answers. It does not infer a return from `kᵢ=n`.

For a fixed nonroot site project instead to completions of
entries there, keeping discards. Once R is included, the
union of these examined records equals the set from R alone.
In particular [Selection §6](Uniform2754WorkerThreeSelection.md#6-repeats-and-identification-on-the-examined-part)
can be used on R for a matching completion from *any*
invocation. The same projection argument applies to a
successful higher history at its address, using its own
offer and completion rules. For a table comparison this
conclusion needs the same examined answers on the compared
calls or the relevant replay premise of §6.1.

To use the singleton in descent, take an examined packet
whose compared answer is equal to its recorded answer and
passes the common judge. It equals qₙ. This identifies the
operands even if the public read preceded the first sign.
The time at which to check agreement is still that first
public read, and a release at p is available only at the
actual entry giving it. The induction neither adds releases
at earlier times nor discounts any repeated physical call.

Two cases still need treatment in a win bound.

* A good offer without a successful return need not give
  an issue at p. A callback returning 1 can be vetoed in
  phase zero by nonzero x26, ending in a miss. A visit can
  also stop after the good HASH. With no successful
  invocation the premise on R is missing. A win at such
  a place needs a price or a proof using absence of release.
* Even with R, a public query can hit qₙ before any release.
  The singleton argument identifies the packet. One still
  needs a price for the early guess or another argument
  covering that first read.

## 7. Reproduction and limits

Use Python 3.11 or later with assertions enabled and the public
[verifier export](https://github.com/bramcohen/shrincsplus-ring-golf/blob/f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1/docs/VerifierImage2752.md#L68-L82).
From a checkout containing this note and the pinned commit,
set `out` to the directory containing the exported `code.bin`
and `data.bin`. From the repository root run

```sh
rev=f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1
work=$(mktemp -d)
git show "$rev":src/KeygenImage2752.lean > "$work/KeygenImage2752.lean"
git show "$rev":src/SignImage2752.lean > "$work/SignImage2752.lean"
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeSignerVisit.py \
  "$work/KeygenImage2752.lean" "$work/SignImage2752.lean" "$out"
```

[The check](scripts/Uniform2754WorkerThreeSignerVisit.py)
uses the pinned buffers and the
[local instruction reader](scripts/Uniform2754WorkerThreeSignerSlots.py),
including arithmetic right shift for the upper verifier.
No real key, answers or submitted bytes are required. The
full test uses two temporary streams of artificial packets,
about 233 MB together, removed on close. It has three parts.

* Re-encode the 13 extra instructions and compare all 632
  common pairs, every direct destination and the four
  return words, including both register fields and the displacement.
  Propagate possible register differences over
  the resulting control graph. At a join take their union,
  separating the phase and the temporary x7−1 so the
  `5cb4` edge in §2.2 is reached only in phase two.
  Check all 100 loads, the six writes of x1 or x31 and
  the four tree HASH sites. From signer entry trace the
  first 42 mark writes through `60dc`, counting the 218
  extra steps. For two messages compare the PC sequences
  and, at eight stops, every register and all memory outside
  the message. These include the states before and after the
  first group and chain HASH and a stop inside the first
  mark copy. The base ranges are justified on paper
  in §2.2. With those bounds, check equality before
  all three data reads of x31, each in phase two, and
  re-encode every use and definition of x3 between the leaf
  return and tree return. Only the saved link
  and returns can use a differing register in the common
  instructions. Also check the success loads and branch
  into save_top, the six instructions of clear setup and
  loop, the 33 HASH sites, two halts and six dispatch blocks.
* Supply a synthetic selected top or miss, and tree statuses
  **at their return sites**. Execute the actual preparation,
  scans, paid prefix, handlers and reloads. Test the two
  exclusions, omissions of exclusions on later failures,
  repeated places, the 26th paid slot, all six status-four
  exits and the final scan on both skip and failure branches.
  The final-scan fixtures start with a supplied scan index.
  At each height also use 26 consecutive owner misses at
  the same place in one sign. Check one visit to `7164`
  with the expected p and paid slot on every launch.
  Supply the intermediate state
  at MenuReady using the current p and d, fill the old
  private storage with nonzero bytes and set the prior
  refusal count to 13. Execute the real clear, launch and
  initialization to Seek. Check all active flags, frame
  bounds, empty lists, counters and the three load addresses.
  The untouched old list bytes remain nonzero. These tests
  supply the owner return status as in the other handler
  tests. The option `--retry-only` ends here.
* Separately load the actual three images with an artificial
  key and two synthetic messages. Use one fixed response
  function of the full packet, including controlled test
  values for tree nodes and draws. Run each program from
  entry through its halt test. No tree, handler, cache,
  counter or intermediate machine state is supplied in
  this part. Both cases skip an out-of-range answer and
  a mismatched token before the salt wraps to zero. The
  leaves are (381,982,323,405), p=108886207869, d=6. The
  two tickets select owners 0 and 63, with different
  routes and cuts. Pass the keygen output and issued bytes
  unchanged to the verifier.

Python 3.11.18 and 3.15.3 produced identical output for
both complete messages. The SHA-256 of the 879 bytes of
standard output was
`1c11cc931f9c01393fbb9318a43dce47ed94fee75fe5a80d2a6dfdef78d61fea`.

| Check | Result per message |
|---|---:|
| HT3 requests equal to keygen, in order | 381545 |
| Requests on sign, including one seed and three scans | 3256079 |
| Equal ordered sign requests after removing those four | 3256075 |
| Verifier requests found on sign, with multiplicity | 2254 |
| Final verifier requests equal to keygen's root requests | 3 |
| Equal verifier requests from first upper draw through the end | 1706 |

The comparisons are on full packets. The inclusion check keeps
multiplicities without assuming the signer issued its calls in
verifier order. Both verifications passed, the lower opening
fields differed, and every parsed field after the salt matched
its signer slot. These examples test the implementation and
the separation of the inputs in §6. They give no estimate of
a probability or mean signing cost.

The result here is on paper. In particular it gives a source
for a successful issue **once the actual log entry is known**.
It does not prove that a given verifier win matches an issue,
that unused requests have independent answers after conditioning,
or that any specific physical price has been paid.
