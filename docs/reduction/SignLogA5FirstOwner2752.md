# Actual initial invariant and first descent on the capped owner

At each first seek take its own SearchStart and installed witnesses.
Retain both AtSeek records, parameters and cleared flags, initial
paired inventory, equal frame limits, divisors, positions and packet,
equal row inputs and label limbs, exact allocation spacing, empty
bucket tables on frames 2 and 3, Held and both fresh counters.
The four ports come from Ready.packet. The two x27 values are 131.
Thus both Heap.Active records hold. For each inner frame the dword
at +24 is zero. Its low and high halves are STEP and CUR. Empty
child counts make Waiting at step zero true for every inner frame,
so both Heap.Seek.Prepared and AtRoot hold. This construction uses
the log installation, without an Installed proof for the old image.

At allocation every nonroot frame has strict room. Drop the root of
Nodes and FitsRows. Every capacity in the remaining list is positive
by the three concrete schedules. For a frame in the first row use
frameInterval with its offset to obtain LIMIT = START+32·capacity.
For later frames recurse on the suffix. Prior transfers START and
LIMIT, and the zero inventory gives END=START. This does not require
the previous signer's firstList addresses, which depend on its old
capacities.

For the first descent use a state at seek of frame j with 1 ≤ j ≤
count, keeping both original memories and every register outside
TopSeek.scratch. In particular x3, x6, x7, x26, x27 and all ports
are fixed. All original memory assertions still hold. At j=1 the
root test goes directly to word 6. At every other j, the six-word
seek has unequal x4 and x6, strict room, and the child field equals
framePtr(2j) for inner j and zero at the leaf. Thus it reaches word
6 or word 65. Prove the seek on just words 0 through 5 of the
installed owner code. At word 6 use the nine-word child block, the
one-word mode test and two-word descent, since STEP=CUR=x7=0.
The next node is 2j with no stores. These are all ordinary steps
outside the owner exit windows. Neither the indexed call at 38 nor
any old-image tip code is used.

At depth i the frame is 2^i. From depth zero the root costs 13,
each later inner level costs 18 and the final test costs 6. Thus
the first tip at seek+260 has cost 18·height+1 ≤ 109. To place
this in Advances use the actual initial pair with residual
ownerAllowance, and one move for the entire descent. The tip
case has residual ownerAllowance−(18·height+1). Both memories
and the nonscratch registers still agree with their respective
starts, the two x4 registers are framePtr(count), and the tip
owner number is zero. Admit further phases by disjunction with
a later invariant. The only remaining progress obligations are at
the first tip and in those later phases. The initial branch has a
concrete witness from Front, even with an empty later invariant.
