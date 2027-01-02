# Prefix ranks (6.2.2, prefix)

For an occurrence of date s, optional slot t, define
B = 4*(s/4), m = BandOrder.moved j B and

    phase = 8*(s/4) + 4*m.toNat + s%4,
    rank = phase*N + tie.

Use bounded ties below N distinct at equal dates on the live set.
Then ranks are injective there. Indeed a smaller phase gives
strictly smaller rank since phase*N+tie < (phase+1)*N.
Equality of phases implies equal block, moved bit and date by
the two remainders. Recover tie by cancellation.

Every birth (slot none) of date r < B precedes this occurrence.
Births of date r < s also precede it, since within block births
have m=false. At a slot t>j and t≤s every birth of date
r < 4*(t/4)+4 precedes the request. If s is past the block this
follows from the first rule. Otherwise the request is moved and
all births of its block have phase strictly below it. Finally,
equal movement status orders a pair by date then tie, as needed
for the earlier extras and first markers. These facts do not
depend on the assigned labels.
