# Exact reply and nonce of the selected lower tip

At level zero the selected pointer is the occupied slot in W 0.
Since W 0 is a tip frame, Archive.internal's complementary case
applies. In Born the matching case would give W 0 < count/2, a
contradiction. The remaining case has an earlier heap H, TipAt,
and core exactly tipCore l I h H. Reading back the slot gives

    packCell t a = Tip.high l (tipAnswerH l I h H) ++
      (tipAnswerH l I h H).extractLsb' 0 64
    (Lower.nonce t a).toNat = H.top.recs.length

The low half of the word at offset 16 gives the nonce. Its truncation
to 32 bits and extension to 64 are exact since the room field at TipAt
bounds the occupancy by the leaf capacity (8, 3 or 8).
The wire nonce therefore equals this same old occupancy by KeptHead.nonce.

The logical tip index is the row of the selected place. At HT0 and
HT2 W 0 = 512 + row and the offset is 512. At HT1 below row 960 the
offset is 1024 and W 0 = 1024 + row. For rows 960 through 991,
W 0 = 512 + (row - 480) lies below 1024. The shallow offset is
1024 - 992 = 32, so the same row is recovered.

Retain I, the original Builder and Shared witness, the tree word,
the tip index and nonce and the exact reply together. This identifies
which three inputs the selected packet uses even if other slots
contain duplicate values.
