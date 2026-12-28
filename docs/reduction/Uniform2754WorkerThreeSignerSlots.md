# Saved top, signer paths and final packing at 2,752 bytes

Unrefereed paper argument for the [signer image](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignImage2752.lean#L322-L350)
at `a37ff80d8f24f108da3adcf070232593c1848c4c`. It complements
[Accepted bytes](Uniform2754WorkerThreeBytes.md),
[Ring and owner trace](Uniform2754WorkerThreeRingTrace.md) and
[Upper verifier trace](Uniform2754WorkerThreeUpperTrace.md).
The letter F with an index denotes a wire field. The signer
stores three 64-bit limbs per field at

    f(i) = 0x70000 + 24i,    0 ≤ i < 180.

Verifier records have a different stride. We compare field
values. PCs in this note are hexadecimal.

## 1. Local claims and their assumptions

* A fixed ordered pair of top nodes determines a packet mark.
  Saving them produces exactly the two words required in
  `TargetReady.tokens`. Equality to the opposite top operand in
  the verifier then gives the mark premise of Accepted bytes §5.
* On a paid visit the profile saved for packing equals the
  profile of the same digest place. Along a continuing descent
  the reverse writer assigns all 41 sibling fields to exactly the
  slots used by the verifier. In particular **HT1 and HT3 both
  keep the modulus-one edge** on short paths.
* The final packing block, entered with profile k, returns success
  exactly for a buffer of 180 field values within the split
  radices for k. On success it writes `Wire.pack` of those values.
  In particular this conclusion about the bytes can be proved
  from equality of unsigned fields, even if a signer proof has
  yet to construct a dependent signature object.

These are implications at the indicated PCs. Use the actual
[generated code](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L933-L947),
unchanged ROM and the standard sign layout. At each entry assume
the named operands and all live inputs specified below. In
particular, require the following of the intervening routines.

1. For the top copy, the ordered selected root pair and its
   descendants have the indicated live pointers and labels.
   For an opening, the selected pair pointers in x17,x18 and
   their descendants follow that same convention. Children are
   ordered, in range, addressable by aligned loads and disjoint
   from the destinations of the local writes. Assume the
   [HT return convention](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L906-L918)
   and [owner return convention](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/owner_image_2752.py#L132-L141)
   where those calls are used.
2. Use x2=`0x18d0` **after the prologue**. Section 1.1 gives
   the preservation argument and its control-flow premise.
   The scan has the readiness and history conditions in §3.
   Calls between local blocks
   preserve the needed saved labels, tokens, quotients, positions,
   path cursor, profile, opening inputs and already filled fields
   until their last use. The top used on descent is still the
   top from setup. The selected marks, digit vectors, sibling
   values and nonces are those of this pass and lie in the stated
   ranges. These data must be supplied by the actual tree,
   scan, offer, ring and menu computations.
3. For each partial field store require the untouched limbs to
   be zero, or use the successful pack test as detailed in §6.
   The relevant words start at zero by
   [`initialState_sign_getMem_zero`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignInitialZero.lean#L13-L30)
   and [the data placement](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignImage2752.lean#L330-L348).
   Repeated partial writes to these same fields never change
   their unused limbs. Proving preservation by all other routines
   is a separate frame obligation.

These hypotheses are about states and values. They assume no
equality of the final byte strings. The proof does not give a
whole-signature time bound or prove that search must succeed.
Use the local steps with sufficient fuel, or along an actual
successful execution.

The order of use matters. Establish the initial tree inputs
and the frames of the calls **inside** that tree. For the owner
menu, Selection §3.1 first gives the increasing tip indices
directly from START, END and LIMIT. That is all the selector
information the cache induction needs. Apply
[Selection §1](Uniform2754WorkerThreeSelection.md#1-statement)
to its actual successful return. That local result supplies
the pointers in item 1. Apply the copy or path argument here
to those pointers. Only then carry the resulting live values
to the next invocation. For example, §4 supplies the HT0 carry
before the owner launch.
[Upper inputs §5.3](Uniform2754WorkerThreeUpperInputs.md#53-two-memory-intervals-across-the-calls)
treats the carry and digit intervals, and
[Lower inputs §§2–3](Uniform2754WorkerThreeLowerInputs.md#2-lower-rows-independent-of-the-requested-opening)
treat the lower data and owner menu. Selection does not
assume item 2 across invocations. Each use of a value here
still needs its own preservation up to that use.

### 1.1 When x2 holds the state address

In [the loaded state](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/ShrincsGolf/Programs.lean#L44-L53)
x2 is the [data base](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/ShrincsGolf/Riscv.lean#L27), `0xff6000`.
The first two words at `1000,1004` are `00002137,8d010113`.
LUI sets x2 to `0x2000`, then ADDI adds the signed immediate
`−0x730`. Thus x2 first holds `0x18d0` at `1008`.
The next two instructions set x11 to zero and call HT3.
See [the invocation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/SignEntry2752.lean#L39-L49)
and [start](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/SignEntry2752.lean#L72-L82) at `c32b017aa`.
The sign image is identical at the two pins.

For preservation take any subsequent segment whose executed
PCs stay in the image at or above `1008`. Check the 7,964
words by opcode. The 1,055 stores and 906 branches write
no register. Each of the 35 system words is ECALL. A
continuing call uses [writeHash](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/ShrincsGolf/Riscv.lean#L178-L181),
which changes only memory and PC. The other words have
opcodes `03,13,33,37,67,6f` in hex. Any register write
in [an ordinary step](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/ShrincsGolf/Riscv.lean#L135-L150)
uses bits 7 through 11 as destination. The only words
with destination two in these classes are the first two
above. Since [fetch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c32b017aa92485ad4c4e6ad654ed895ed13c8ea9/src/ShrincsGolf/Riscv.lean#L155-L160)
uses the image directly, induction on the executed steps
proves preservation throughout the segment.

The check in §8 places every direct branch and jump target
in this range. For the 51 indirect jump sites use the
specified call and return destinations on the trace. The
caller still has to establish those destinations when
applying the local arguments. A register check by itself
does not establish where an indirect transfer goes.

## 2. Saving the top and computing the mark

Let `B=2^120` and `N=131B`. All tree labels in this section are
below N. The two ordered nodes are `Y₀,Y₁` at heap positions 2
and 3. Use the [one-based top heap](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752TopScan.lean#L12-L31).
For `2≤j≤823` the saved address is `S(j)=0x50000+32j`.

At `1018` enter [`save_top`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L92-L134).
The two starting pointers are stored by SW at `S(2),S(3)`.
Before copying a slot j its low 32 bits hold the original pointer.
The three doubleword copies use that pointer in x7 and leave the
last word in x10. If `j<412`, the two halves of that word are
the source pointers to the ordered children. Store them at
`S(2j), S(2j+1)` and replace the two halves at `S(j)+16` by the
corresponding new addresses. For `j≥412` retain the tip data.
Induct in increasing j. Each non-root slot has exactly one such
parent, which is processed earlier. The destinations occupy
`[0x50040,0x56700)`. This proves the claimed layout including
both branches needed on a later change of leaf.

The [inherited divide routine](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L290-L295)
is the interval `151c..1560` inclusive, taken from the signer
at `2644..268c` exclusive in [the old image](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29Images.lean#L154).
With dividend `x11·2^64 + x10` and divisor `0 < m = x12 < 2^63`,
it returns the quotient in x11:x10 and remainder in x12.
Write U,V for the original high and low words and
`q₀=U/m`, `r₀=U mod m`. DIVU and REMU at `151c,1520`
put q₀ in x13 and r₀ in x5. The next two words initialize
x6=0 and x7=64. After j iterations, 0≤j≤64, put

    Pⱼ = r₀ · 2^j + V / 2^(64−j).

The invariant at `152c` (or `1554` when j=64) is

    x6 = Pⱼ / m       x5 = Pⱼ mod m       x7 = 64−j
    x10 = (V · 2^j) mod 2^64              x13 = q₀.

Indeed `152c..153c` form twice the remainder plus the
top bit of x10 using SLLI, SRLI by 63 and OR, then shift
the low word and quotient left once. The new dividend is
below 2m. BLTU at `1540` skips the SUB and ORI precisely
when this dividend is below m. Both choices give the
divmod of `Pⱼ₊₁`. Since `Pⱼ < m·2^j`, x6 fits in j
bits and its next shift for j<64 loses none. Decrement
and BNE at `154c,1550` give exactly 64 turns. The result
moves at `1554..155c` join the low quotient to q₀ and
supply the remainder. The final JALR uses x1. The routine
writes no memory and changes only x5,x6,x7,x10–x13,x28.
This also justifies its uses on path and leaf values below.

For `j=0,1` put

    zⱼ = floor(Yⱼ / 2^19)
    tⱼ = floor(zⱼ/5) mod 75723
    Qⱼ = floor(zⱼ/(5·75723)).

At `107c` and `10b4` the cross-word shift by 19 forms zⱼ.
Divide by `5·75723`, then divide the remainder by 5. Writing
`zⱼ=5·75723 Qⱼ+5tⱼ+ρⱼ` with `ρⱼ<5` proves the stores

    mem64 [4992+8j]  = tⱼ
    mem128[5008+16j] = Qⱼ.

For any packet p with HT3 row x, set `s=[x≥256]` and define
`mark p = t_(1−s)` as a member of `Fin 75723`. This definition
uses only the selected top pair and the place. It gives the
[`tokens` field](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignGateTarget.lean#L43-L54) on every
packet, including repeated occurrences. Supply the other
register and table fields separately. With them,
[`target_run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignGateTarget.lean#L142-L179)
and [`Ready.route`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignGateRoute.lean#L39-L50)
implement comparison to this mark.

For a prescribed mark it suffices to show equality with this
function on the relevant packets. In particular, if top descent
has identified the opposite operand y with `Y_(1−s)`, then
`mark p = ((y / 2^19) / 5) mod 75723`. This proves the hypothesis
needed for `Digest.pick` under that identification. It does
not infer the selected pair from a public-key equality.

[`Stores.Keeps`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignStoreFrame.lean#L12-L33)
protects 4992, 5000 and ROM. It does **not** by itself protect
the two quotients at 5008 through 5039. Include those four
words and the saved heap in the frame used for §4.

## 3. A paid digest and its profile

Take the scan with message m, the top mark from §2 and table H.
Assume [`Ready`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignGateHash.lean#L19-L25),
[`Loaded`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752LoopTape.lean#L22-L37) and the
hypotheses of [`Live.history`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignHistoryPath.lean#L110-L120).
Use its paid branch, with i the current zero-based visit number,
`i < 2^25`. Let A be the actual reply at i. By
[`Ready.call`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignGateHash.lean#L46-L60)
this request is [`index`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/HonestSaltHistory.lean#L20-L21).
Take the packet equalities in the proof of that call. They
[put at 4104 and 4112](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SaltBlockSteps.lean#L26-L55) the
low 64 bits and next 28 bits of

    t = (H(seed).toNat + i) mod 2^92.

Indeed the low addition wraps precisely on the unsigned carry
test, and the high word is masked again after adding that bit.
See [the wire](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/HonestSaltWire.lean#L14-L41) and
[`stream_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/HonestSaltWire.lean#L63-L80). These equalities
include wrap at `2^92`. By `message_eq` this is the verifier's
`msg t m`. In countdown notation this is also
[`nonce_index`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752LoopTape.lean#L40-L51) with
`n = 2^25−1−i`. The equality here uses the actual preparation
before HASH and does not require the assumption in
[`attempt_query`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/IssuedSaltQuery2752.lean#L60-L80) that
a stamped pack has already been supplied.

The [reply write](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignGateHash.lean#L27-L30)
has destination 4160 by [the frame proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignGateHash.lean#L62-L75).
Apply `writeHash` to `atHash s`, the state **after**
placing t. The four answer stores put A at
4160 through 4191 and spare the two words of t. At `13c0`,
[`Paying`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignHistoryPath.lean#L100-L106) gives
[`Advanced`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignHistoryPath.lean#L26-L37) and
[`Arguments`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignHistoryPath.lean#L48-L54), including
[`Indices`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignHistoryReads.lean#L18-L22).
Thus the memory is that of this reply, and x16,x13,x12
hold `lf1,lf2,lf3` for the picked place. Use the names
`u,v,w,z,V,W,Z,raw` and `lf0,…,lf3` of Accepted bytes §2.

[`to_attached`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignStoreDecode.lean#L47-L67) reaches `1b48`
in 310 ordinary steps and 424 cycles. In particular the low
two words of F0 equal those of t. This statement does not
specify the resulting profile, so retain its three subruns.

* [`enter_decode`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignStoreVisit.lean#L68-L82)
  uses [14 words](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignStoreVisit.lean#L13-L16) that leave
  x16,x13,x12 unchanged and do not touch the answer. The cursor
  and profile of an older visit are irrelevant.
* The [283 instructions](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignStoreDecode.lean#L14-L36)
  at `16dc` are [the relocated field block](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L290-L295).
  For the first stores use [`metaView`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29FieldMeta.lean#L8-L41).
  At `16ec` the AND by 511 gives `lf0` from u. The four stores
  at `16f0..16fc` put the leaves at `4328+8l`. With
  `a=[lf1≥960]` and `b=[lf3≥312]` the remaining doubleword stores
  through `177c` give

      4320   p = lf0 + 2^9 lf1 + 2^19 lf2 + 2^28 lf3
      4360   r = raw / 2^35
      4368   o = (raw / 2^29) mod 2^d
      4376   d = 6 − [lf1<960] − [lf3<312] = 4+a+b.

  The ORs for p have disjoint bit ranges. The route takes
  `u/2^35` followed by the low 14, 2 and 1 bits of v,w,z.
  The head o uses at most six bits, all in u. From `1780`
  onward the only stores in the decoder are the byte digits
  `D₀,…,D₄₆` at 5120 through 5166. Apply the arithmetic in
  Accepted bytes §2.2, steps 2–5, with the
  [alphabet bytes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L60-L78)
  starting at `0xffc000` and `255^6` at `0xfffc70+24`.
  The six half-open inherited intervals of
  [Accepted bytes §2.2](Uniform2754WorkerThreeBytes.md#22-the-inherited-instructions)
  have the following signer placements. Add `0x1a4` to
  each **legacy verifier** PC, independently of the two
  current images' layouts.

  | Old interval | Signer interval | Operation |
  |---|---|---|
  | `1538–15ec` | `16dc–1790` | metadata and V / 5265 |
  | `15f0–1678` | `1794–181c` | first two symbols, third index |
  | `167c–16bc` | `1820–1860` | guard and loads of W,Z |
  | `16c8–16f8` | `186c–189c` | ranks as two 48-bit limbs |
  | `16fc–18d4` | `18a0–1a78` | six base-1445 digits |
  | `18d8–19a0` | `1a7c–1b44` | three base-2025 digits |

  The x17 loads at `1790,181c,189c,1a78` give
  `ffc000,ffe000,ffc000,ffd000` in order. With the
  offsets 0, 510, −232, 1020 and −186 these give the
  alphabet starts relative to `ffc000` at 0, 510,
  7960, 1020 and 3910. The words at `1860..1868` form
  `2^24−912` and load 24 bytes further on. Hence the
  two reductions and MULHU/MUL use exactly `255^6`.
  The final JALR at `1b44` takes the saved link
  `13f8` with no other data access. This accounts for
  all 275+4+3+1 words. An application of
  [the older physical theorem](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Alias29FieldPhysical.lean#L51-L60)
  would have to supply its old table and gate hypotheses.
* At `13f8` [`profileCode`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignStoreVisit.lean#L17-L25)
  loads 4336 and 4352. SLTIU followed by XOR with one gives
  a and b. The shift and OR give `k = a+2b`. The stores
  at `1418` and `1424` set `mem64[0x1900]=k` and
  `mem64[0x1908]=0x710e0=f(180)`. See
  [`profile_run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/SignStoreVisit.lean#L55-L66).

This proves the profile equality at entry to the descent on
**each** paid visit. It depends only on the place, including
when a later visit reuses an earlier salt on another signing
call with the same m and H.

## 4. Opposite siblings

### 4.1 The address and side

Use the [writer](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L435-L544),
[table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L546-L554),
[attached visits](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L632-L650) and
[owner branch](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L886-L905).
Each table row gives a half-open PC interval [Begin,End).
For HT3 the two LUI and ADDI pairs at `1b48..1b54`
(first through last instruction) set x17 and x18 to S(2) and S(3).
The writer loads through those addresses. Entries for the
other six routines follow successful tree returns.

| Routine | Begin | End | Row of halfwords | Depth L |
|---|---:|---:|---:|---:|
| HT3 | 1b48 | 1c78 | 3 | 9−b |
| HT2 | 1c9c | 1d68 | 2 | 9 |
| HT1 | 1e24 | 1f0c | 1 | 10−a |
| HT0 | 1f88 | 2054 | 0 | 9 |
| owner 4 | 71a4 | 7240 | 4 | 4 |
| owner 5 | 725c | 72f8 | 5 | 5 |
| owner 6 | 7314 | 73b0 | 6 | 6 |

Exactly one of the last three rows is used, according to d.
For HT set `i=lf_l−s·cut_l/2`, with `cut=(512,960,512,312)`
and `s=(0,a,0,b)_l=[lf_l ≥ cut_l]` as in Upper verifier
trace §6. Thus a and b are the short-path bits for HT1
and HT3. Exactly when s=1 the code subtracts `cut_l/2`
and halves the initial mask. For owner set `i=o`. Thus at entry to
the loop x19 holds `i < 2^L`, x20 holds `2^(L−1)`, x21 is
`0xffb300+32·row`, and x22 holds the cursor from `0x1908`.

At turn j starting at zero, x17,x18 point to the ordered children
of the prefix of i of length j. The AND and conditional swap
make x17 the child chosen by bit `L−1−j` and x18 the opposite
child. The two LDs from x18 give the opposite label y.
The mask shifts right. If another turn is needed, x21 advances
by two, and LWU at offsets 20 and then 16 of the **selected**
child puts its right child into x18 and left child into x17.
Thus the invariant holds for the next turn. No comparison of
the labels is needed to recover the side. The same induction
identifies the reverse of the verifier's order, since that
verifier shifts i by one at every parent and ends with the
remaining bit.

The full heap index at the tip is `2^L+i`. These indices are
512 through 1023 for HT0 and HT2. For HT1 they are 1024 through
1983 on long paths, 992 through 1023 on short paths. For HT3
they are 512 through 823 on long paths, 412 through 511 on
short paths. In particular at the root of HT3 the branch bit
is `[lf3≥256]` on both lengths.

### 4.2 Three kinds of write

1. **Top.** On HT3 at j=0 the shifted mask is nonzero and the
   table pointer still equals its initial value. The pre-shift
   AND result in x7 gives the selected side by comparison with
   zero. Complement the side and multiply by 16. The two loads
   at 5008 plus this offset copy `Q_(1−side)` of §2 to the
   low two words of F139. This skips the placeholder halfword
   and leaves the field cursor unchanged.
2. **Leaf.** On every HT at `j=L−1` the shifted mask is zero.
   With [`CT`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L22-L41) equal to
   `C=(54398,55563,55713,55304)`, divide y by `C_l`.
   Write the quotient to the low two words of `F_(140+l)`,
   and the remainder to `STATE+32`, the next target. LWU
   at offset 16 of the selected tip supplies the low word
   of `F_(134+l)`. Assume `y<N/2` on HT1 and HT2 and `y<N`
   on HT0 and HT3. The quotient fits the two words and
   the cursor stays fixed.
3. **Ordinary.** This includes **every** owner turn. Load m as
   an unsigned halfword, subject to the override in §4.3.
   For `0≤y<N` the quantity written is

       q(m,y) = y / m                              if m is a power of two
              = 131 · ((y mod B) / m) + y / B     otherwise.

   In fact `m AND (m−1)` selects the case, including m=1 in
   the first case. On the other branch x24 retains the high
   digit while the two shifts by eight clear that digit in x11.
   After division the MULHU of the low word and MUL of the high
   word give the new high word by addition. Add the high digit
   into the low product and propagate the unsigned carry. There
   is no wrap of the pair because in either case

       q(m,y) < 131 ceil(B/m) ≤ 2^104 pathRadix(m) < 2^128.

   Indeed put `Q(m)=⌈B/m⌉` for any m≥1. In the first
   case `y<N` gives `y/m < 131 Q(m)`. In the second the
   quotient of the low part is at most `Q(m)−1`, and
   the final digit is at most 130. In both cases the
   radix is `⌈131 Q(m)/2^104⌉`. This is nonincreasing
   in m and has maximum `131·2^16 = 8585216` at m=1.
   Hence the padded bound is at most N, strictly below
   `2^128`. Use the [rounded radix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/pack_image_2752.py#L35-L44),
   in particular 65537 at 131. For 1≤m≤512 the inner
   rounding increases the argument of the outer ceiling
   by less than `131/2^104 < 1/m`. It can change that
   ceiling only if m divides `131·2^16`, and then only
   when m does not divide B. This gives m=131 or 262.
   Only 131 occurs on the paths in §4.3.
   Predecrement x22 by 24 and store
   both words there. On the last owner turn x17 still points
   to the selected owner.

These are precisely the functions of the sibling in Accepted
bytes §4, including the use of y for the leaf remainder. This
conclusion about the writing direction does not require that
the two children matched. One needs the match to infer a
successful reconstruction in the opposite direction.

### 4.3 Which moduli and which slots

The following lists are in **increasing field order**. An
exponent on a bracketed entry means repetition. They give the
[profile layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/pack_image_2752.py#L22-L32)
grouped by the caller that consumes each slot.

    owner     256 [16]^(a+b) 512 512 128
    HT0       16 16 32 128 128 512 512 124
    HT1       1 [16]^(1−a) 17 32 131 256 512 512 78
    HT2       8 32 32 120 128 512 512 90
    HT3       1 [16]^(2−b) 32 56 128 256

For owner the table stores the reversed list for each d.
For HT it stores the reversed **long** list, with one leading
placeholder for HT3 in traversal order. On HT1 and HT3 the
writer forces m to one when the shifted mask is one, exactly
one turn before the tip. Substituting j=L−2 in the address
`0xffb300+32·l+2j` gives the following **unmodified** ROM
halfwords, including the HT3 placeholder in the indexing.

| Layer | Long j | Address | Value | Short j | Address | Value |
|---|---:|---|---:|---:|---|---:|
| HT1 | 8 | `0xffb330` | 1 | 7 | `0xffb32e` | 16 |
| HT3 | 7 | `0xffb36e` | 1 | 6 | `0xffb36c` | 16 |

On a long path the override is the identity. On a short
path it turns the indicated 16 into one and the leaf branch
skips the unused last halfword. So it is a 16 that goes
away in either shortening.

One can also check this from [the heap rows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/ht3_image_2752.py#L440-L455)
by integer division by two from the tip. Skip the first parent
whose sibling has the separate carry field, and the HT3 root.
For HT1 the long grandparents are 256 through 495 with modulus
one and their parents are 128 through 247 with modulus 16.
Short grandparents 248 through 255 have modulus one and go
directly to the band for 17. For HT3 long grandparents 128
through 205 have modulus one, followed by two 16s. Short
grandparents 103 through 127 have modulus one, followed by
only one 16. The other bands give the constant lists above.
See also [the three shapes](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752Trees.lean#L63-L108),
[the top heap](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Uniform2752TopScan.lean#L15-L30) and
[the owner profile](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/owner_image_2752.py#L22-L31).

The five lengths sum to `(4+a+b)+8+(9−a)+8+(7−b)=36`.
Each descent saves the new cursor at `0x1908`. Since the calls
occur in order HT3, HT2, HT1, HT0, owner and each list is
written backwards, the first ordinary write is at f(179) and
the last is at f(144). The branch at `73bc` checks this final
cursor. Together with F139 and the four leaf fields this
accounts for exactly 41 sibling slots. On a new paid visit
§3 resets the cursor even after a shorter previous execution.

## 5. Remaining fields

The following three copying arguments take the indicated
memory at the time of each copy. In particular they say which
value is disclosed. Showing that the producing computation
made that value and retained it up to that time is required
for the physical release proof.

* At [`row2`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L697-L713) three
  words at 8192 are copied into F1. Source and destination
  advance by 96 and 72 respectively. With i starting at zero,
  the loop copies three words from `8288+32i` to `f(4+i)`,
  increments by 32 and 24, and decrements the count from 44.
  This accounts for the guard and rows 2 through 45, ending
  just before F48.
* At [`opening`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L903-L920)
  take the bytes at 5188 and 5196 to be bits `b₀,b₁`.
  Starting from the owner pointer in x17, at `73c4` add
  `4b₀` to the pointer, and separately add `4b₀ XOR 4`.
  LWU at displacement 16 gives the selected half pointer in
  x17 and opposite half pointer in x18. The triple at `x18+24`
  goes to F2. At `7400` use the same calculation with `b₁`
  on the selected half and displacement 48. This gives
  the opposite quarter's triple for F3. LWU at displacement
  48 of the selected quarter supplies the low word of F138.
* Use [`reveal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L557-L631)
  for HT3 after HT2's path, HT2 after HT1's, HT1 after
  HT0's, and HT0 after opening. The target starts are
  `(48,69,91,112)` in layer order 0 to 3, with lengths
  `(21,22,21,22)`. For column j in the indicated layer put
  `wⱼ=(54,43,54,43)_l` except that the first HT3 width is 42.
  Assume a digit `0≤dⱼ<wⱼ` at `0x42000+8j`.
  The local index is

      zⱼ = sum of wᵢ for i<j, plus wⱼ−1−dⱼ.

  At the top of each iteration x3 points at this digit and
  x4 at the destination field. The offset within the column
  is `wⱼ−1−dⱼ`, including zero on the last digit value.
  In layers 0 through 2 all three words come from
  `0x800000+0x10000·l+24zⱼ`. The base advances by 24 times
  the width. In layer 3 the unsigned test on the remaining
  length minus 22 is true exactly on the first iteration.
  Thereafter subtraction wraps and the test fails. So the
  actual width used in both the cut and the advance is
  42 once and 43 thereafter. With `z=945·lf3+zⱼ`, the low
  two words come from `0x830000+16z` and the zero-extended
  third word from `0xe40000+4z`. This retains bit 128. The
  two bases advance by 16 and 4 times the actual width. In
  all layers x3 and x4 advance by 8 and 24 respectively.
  This writes all fields from F48 through F133 once.

## 6. The final pack test

Use the [split layout](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Wire2752Sig.lean#L99-L110)
`(wᵢ,rᵢ)` of profile k and let `vᵢ` be the unsigned little-endian
triple at f(i) at entry to `621c`. Take x10=k, x1=`0x74ac`.
For `k<4` the packer returns x10=1 exactly if

    vᵢ < 2^wᵢ · rᵢ    for all 180 indices i.                 (1)

On this branch the unsigned output in `[80,2832)` is

    L + 256^2549 H,     (L,H) = Split.refPack (layout k) v.   (2)

Here [`refPack`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Wire2752Split.lean#L188-L200) is applied
directly to the list of triples interpreted as naturals.
The packer is free to change the destination on rejection.

### 6.1 Schedule and split

[Initialization](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/pack_image_2752.py#L72-L116)
rejects any other k. It zeros 344 output words and 26 temporary
words from `0x72000`. These intervals and the field buffer are
pairwise disjoint. The initial x3 is f(179) and x4 is
`8·(80+2549)`. All 36 path calls use width 104 and the radices
of §4 in descending order. They jump to the common schedule
at `67fc` for fields 143 down to 0. Its loop count of 131
covers F132 through F2 inclusive. Thus by
[`layout_eq`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Wire2752Sig.lean#L144-L151)
each call of `68e4` has x3=f(i), x6=`wᵢ`, x7=`rᵢ` in
descending field order. The body subtracts 24 once and returns
via x31 without changing x6,x7 or the loop counter x9.

Let `A,C,D` be the three words in increasing address order,
`w=wᵢ`, `r=rᵢ`, `v=vᵢ`. The
[split](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/pack_image_2752.py#L132-L159) first checks
that `v / 2^w` fits one word. Shift amounts use their low six
bits.

* For w below 64 the tests require D=0 and `C / 2^w=0`.
  For w=0 the high digit is A, and the low insertion is
  skipped. For w=62 the high digit is `A/2^62 + 4C`
  and the low pair is `(A mod 2^62,0)`.
* For the other widths, `u=w−64` lies between 28 and 57.
  The test requires `D / 2^u=0`. The high digit is
  `C/2^u + 2^(64−u)D` and the low pair is `(A,C mod 2^u)`.

These formulas follow by disjointness of the OR operands.
The test at `6998` rejects if the high digit in x14 is at
least r. All r are positive and smaller than `2^64`. Hence
the split and digit checks together are exactly (1) at i.

### 6.2 Insertion and high product

For each nonempty [low insertion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/pack_image_2752.py#L160-L182),
subtract w from x4. The destination starts at that **bit**
address. Put `x4=64n+c` with `0≤c<64`. At `8n` the two
low words shifted left by c are ORed into consecutive words.
If c is nonzero, the upper `c` bits of each low word are
also shifted right by `64−c` into the following word. The
code skips those shifts when c is zero. Thus the inserted
value is exactly `v mod 2^w`, starting at bit x4. The strips
are disjoint in bits even where a word is shared. Every word
access is in the cleared output, since the low strip begins
at 80 and ends at 2629 exclusive, with 203 more bytes
available. By [`layout_radices`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Wire2752Sig.lean#L153-L158)
the sum of widths is `8·2549`. The final cursor is `8·80`,
and reading the low strip gives L of (2).

The [high loop](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/pack_image_2752.py#L184-L201)
starts at the least significant limb of the temporary integer
h, using x14 as carry. With current limb t and carry `c<r`,

    r·t+c ≤ r·(2^64−1)+(r−1) = r·2^64−1.

MUL and MULHU followed by the addition and SLTU therefore
give exactly the new low word and a new carry below r.
After 26 limbs the result, including the final carry, is
`r·h + v/2^w`. The carry test at `69c4` cannot fail for a
suffix that passed all digit checks. Indeed by induction the
new integer is strictly below the product of the suffix
radices, bounded by the full product. By
[`high_fits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Wire2752Sig.lean#L159-L170) that product is
at most `256^203 < 2^(26·64)`. The induction begins with 0
and empty product 1. This proves both directions of (1)
and gives the high component H.

More explicitly, after processing i and before the next
digit put `bᵢ=Σ_{j<i} wⱼ` and `hᵢ=Π_{j<i} rⱼ`.
On a successful array the following invariant holds just
before the carry test at `69c4`, with x14=0.

    x3 = f(i)−24,     x4 = 8·80 + bᵢ,
    unsigned output = 2^bᵢ · floor(L / 2^bᵢ),
    unsigned temporary = floor(H / hᵢ).

It begins with the two empty suffixes at i=180 before the
first digit, with x3=f(179). The insertion argument appends
the next low strip and the high update multiplies by rᵢ
before adding the new high digit. In the forward sum for H
the terms below i total less than hᵢ, which proves the
displayed quotient at every step. This argument also
covers a zero-width digit. The caller can replay the
block from any state with the same profile and field
values, since the two working regions are cleared and
the input field buffer is never written by the block.

The [last copy](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/pack_image_2752.py#L117-L130) writes
exactly 203 bytes to 2629 through 2831. No nonzero bits were
discarded. This proves (2).

### 6.3 What follows on success

For `i=0` or `139≤i≤179` the bound in (1) is at most `2^128`.
For `i=134,…,138` it is at most `2^64`. Hence success alone
forces all unused upper limbs of the partially written fields
to zero. Every other field is written as a triple. For an
actual successful visit it suffices to protect each written
part from its last store up to pack. For success in the
forward direction, supply the zero frame as in §1 as well as
the data bounds. In particular for the special siblings one
can check directly

    N ≤ 2^19 · 5 · 75723 · 2^62 · 190214365
    N / c_l ≤ C_l · 2^w · r,

where `c=(1,2,2,1)`, and `w,r` in the second line are from
the [leaf fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Wire2752Sig.lean#L54-L56). These give
(1) for the quotients, by strictness of the input bounds.

If desired, form [`Sig2752 k`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Wire2752Sig.lean#L58-L70)
by (1) using the entries in order, bundling indices 2 through
132, 134 through 137, 140 through 143 and 144 through 179 as
functions on the four indicated finite domains. By list
extensionality its `fields` are v. Then (2) and
[`pack_toNat`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/Wire2752Sig.lean#L171-L201) give the same
integer as `Wire.pack`. Equivalently compare (2) directly to
`pack_toNat` on the **verifier** signature once field equality
has been proved.

The [caller](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/generators/sign_image_2752.py#L921-L927) loads
x10 from `0x1900`. On return at `74ac`, zero takes the failure
exit at `136c`. Otherwise the only suffix sets x10=0 and x5=1
and halts at `74bc`. It leaves the packed memory unchanged.
The [little-endian read](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Riscv.lean#L59-L62)
is exactly (2), since `L<256^2549` and `H<256^203`.
The [sign output](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Programs.lean#L55-L79) at
the successful exit is therefore this buffer. Equality of
integers implies equality of the [byte vectors](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a37ff80d8f24f108da3adcf070232593c1848c4c/src/ShrincsGolf/Parameters.lean#L64-L67)
by `BitVec.eq_of_toNat_eq`.

## 7. Use for binding a log entry

Take an actual successful sign entry as above, and a successful
verifier on the same message and salt with the same H. Use
Accepted bytes §2 on the verifier and §3 here on the signer.
The equality of the tag-three queries identifies A, hence
the place and profile. Assume agreement, by role and with
the specified order, of

* the guard, 46 ring marks and 86 upper marks in full,
* the four HT nonces and owner nonce, and
* the 41 opposite siblings, including the opposite saved top.

Then F0 agrees by the salt. Sections 4–5 here and the inverse
identities of Accepted bytes §4 identify all other fields.
Equation (2) on this issued entry and Read on the submitted
buffer therefore prove equality of bytes as in Accepted
bytes §5. This supplies the packing and slot part of Bind
for these entries. The entry must still be found in the
actual log. In particular this implication assumes neither
that all visits succeed nor that all examined records are
released. The correspondence of physical search records,
their releases and the agreement assumptions above remain
separate obligations.

## 8. Reproduction

From `docs/reduction`, with Python 3.11 or later and assertions
enabled, the first command checks arithmetic only. The second
also runs the indicated ordinary instructions on synthetic
inputs, checking the hashes of both literal arrays first.

```sh
python3 -IB scripts/Uniform2754WorkerThreeSignerSlots.py
git show a37ff80d8f24f108da3adcf070232593c1848c4c:src/SignImage2752.lean |
  python3 -IB scripts/Uniform2754WorkerThreeSignerSlots.py --image
```

To check the generation separately, from the root of the
pinned source run `python3 -B generators/sign_image_2752.py --check`.
To also compare the generated binaries and 49 label addresses,
run the following from that same root.

```sh
out=$(mktemp -d)
python3 -B generators/sign_image_2752.py --check --out "$out"
python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeSignerSlots.py \
  --image --export "$out" < src/SignImage2752.lean
```

The [local check](scripts/Uniform2754WorkerThreeSignerSlots.py)
reads 7,964 instructions and 40,960 data bytes. It executes
the prologue from the loaded x2, checks all possible x2
destinations and all 1,377 direct targets, and reads the
four halfwords in §4.3 before the override. It reassembles
the 18 divide and 283 decoder words. The 3,108 division probes
check the invariant of §2 at all 65 prefixes apiece. The 2,025
direct decoder probes cover all 15,510 pairs of lookup position
and possible alphabet index, checking the eight metadata words
and all 47 digits. The values at decoder entry are synthetic.
The separate position check starts before this routine.

The checks also include a copy of 822 heap nodes, 48 position
probes, 7,048 path probes
(all eligible HT leaves and owner indices per profile), 8,890
individual mark positions and four opening choices. For packing
start at `74a4` with k at `0x1900`. The call at `74a8` sets
the actual return link. Check the caller through the success
or failure HALT address, stopping before that ECALL. For the
12 valid packs compare the two §6.2 suffix expressions on all
2,160 carry tests against independent forward sums, including
the case with every digit maximal. The check also covers 80
out-of-range buffers. Both Python 3.11 and 3.14 gave the same
output with `--image --export`, SHA-256
`df0d975248e2c59d81dc0147876ae70a3f98ece2cb447897ca8bcfad8bf51400`.
Position probes use synthetic replies. Mark probes test the
individual columns without requiring a common row sum. No tree search, hash call, key
or distributional claim is involved in these checks. They
are reproducible checks of the local calculations, with no
new Lean theorem.
