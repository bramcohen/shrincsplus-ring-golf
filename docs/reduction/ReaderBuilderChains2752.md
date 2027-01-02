# From a listed suffix of chains to all remaining endpoints and marks

W21.151 uses NonceBuilder2752 and NonceUpperMarks2752 on ad6e3b59b.
Induct on Via l h flag n d s t. Keep an arbitrary list es of length d
giving Earlier s d (TopChain.table es), the input coefficients cs
with n ≤ 25, x4 = f, x27 = f%12, and the tree at 0x2008. AtChain
supplies the digit. Keep Listed at the current chainsLs with count
chains l − d, index d and es. If B is its evaluation at mixed r H,
the conclusion for each d ≤ j < chains l is

~~~lean
let m := B.getD (j-d) []
EndRead t j (m.getLastD 0) ∧
  (flag = 0 → ∀ k, k ≤ rounds l → MarkRead l t (slot l j k) (m.getD k 0))
~~~

At the end the index interval is empty. In next, split Listed at the
first bind and again inside the continuation. Its chain length is
rounds l by builderWidth. The new endpoint list is es appended with
the last element of the evaluated first chain m. The evaluation of B
is m cons the evaluated suffix. Apply chainStart, PacketAt.ready
and BuilderReplay.body. Preserve Earlier at each old index using
Chain.frame' before the address 0x6000 + 24*d. The largest offset
16 at a smaller index lies strictly below that address. Use
TopChain.appendBelow there and appendAt with the new EndRead at d.
Use the same frame below 0x6000 for coefficients (24*i plus at most
16 above 0x5000, i < 25) and at 0x2008 as in chain_agree. Chain.regs
keeps x4 and x27, and Chain.next restores AtChain.

For j = d, Via.frame on the remaining path preserves the new
endpoint by the same strict address inequality at d+1, under either
flag. For flag zero it preserves each earlier slot by earlierMark
as in SavedRuns.after. For j > d use the induction result and
getD_cons_succ. No padding assumption on unsaved marks is used.
