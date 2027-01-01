# Owner installation preserves the entire bank

The frame Beyond in SignLogOwnerTreeStart2752 permits changes in the
first 512 bytes of the HT0 alternatives. An abstract bound of 0x800000
on a head pointer permits equality and hence a write at the first bank
word. Use the allocation trace itself.

    installHigh (pc : s.pc = h.entry) :
      ∃ t, Steps SignerLog.image s (h.cost+390) (h.cost+390) t ∧
        ∀ q : Word, 0x800000 ≤ q.toNat → t.getMem q = s.getMem q

After the prologue and rows_run let w be the row endpoint. Apply
trace.nodes (layout h) at base 0x104000. The first two capacities are
0 and 12250. The first row therefore advances the pointer by zero.
The two nodes of the second row have indices 2+j with j in {0,1}.
Node.limit, zero extended, gives

    (headPtr w (2+j)).toNat = 0x104000 + j*(72*12250) + 32*12250.

Both sides of the computed addition fit in 32 bits. Even adding the
largest slot offset 8*63 leaves an address below 0x800000. Use
Cleared.other for all high words in finish_run, then Fixed.mem through
the allocation and outside through the prologue. For dispatch compose
select_tree, call_tree and installHigh, with the sole selector write
at 0x18f8. Compare this execution with dispatch by same_end at the
common instruction count. Thus its original Dispatched witness and
the high frame apply simultaneously. The menu clear preserves every
such word by OutsideMenu. For rows the same words are Safe, for
metadata they are outside the slots, and for copy they are excluded
by Written.bounds. This gives the required bank equality through the
first seek, without assuming a stronger Beyond of the installer.
