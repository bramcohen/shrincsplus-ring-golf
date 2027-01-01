# Bounding the owner bucket store

Carry headPtr(s,j)+512 ≤ 0x800000 in natural addresses for each of
j = 2, 3. The weaker inventory inequality headPtr ≤ 0x800000 does
not suffice. For example a base of 0x800000 meets that inequality
and the first head store would change high memory. The actual
installation excludes this. From each SearchStart.installed take
Ready.allocated, use Prior at framePtr(j)+8 to transfer the head
pointer from the allocated state and apply installedHead. The two
bases are 0x104000 + i*(72*12250) + 32*12250 for i = 0,1.
The extra bound survives unchanged head fields, in particular
OffCursor.field on scans.

At the indexed append take the same hypotheses as table_step and
the bound above on the active physical head. By chain_end the stored
address q is the head cell base+4*k for k < 128 or x+28 for an
occupied record x. For the first use head_range for the lower bound
and the carried 512-byte allowance for the upper bound. For the
second Occupied.entry gives 0x104000 ≤ x and x+32 ≤ 0x800000.
In either case q and its aligned dword lie in [0x104000,0x800000).
Hence setWord32 at q preserves StableWords, as does no store.
The paired Appended result identifies the same q on both sides.

Take both_appends before forgetting Steps. Its common return PC
is seek+576 on acceptance or miss on failure, outside the owner
stop windows for every height. Apply OwnerWalk.ordinary with costs
at most 2568 per side. Transport the original paired buckets through
appending and loaded by equality of memory. On acceptance apply
Buckets.accepted with the original room proof, the two pending zero
links and the candidate registers. On failure apply Buckets.miss.
The result ends before advancing END. The saved location lies above
all frame descriptors, so the two precise head bounds still hold at
this point. No claim about arbitrary stores in an unallocated heap is
needed.
