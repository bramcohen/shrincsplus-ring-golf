# Caller memory at the physical return

Let `Safe q` be the disjunction of `q.toNat < 0x2000`, membership in
`[0x6210,0x80000)`, and `0xff6000 ≤ q.toNat`. Write `Frame s t` for
`∀ q, Safe q → t.getMem q = s.getMem q`.

Strengthen the conclusion of `bounded_signer_span` by replacing the final
span with `Frame s w`. Use the same witnesses. Compose `LeafAll.call_caller`
on the control entry and builder with `CallerFrame.firstSeek` on the
above-record and below-heap clauses and the first parent. The latter accepts
the larger middle interval beginning at 0x2060. Keep this frame on FirstSeek.

The traversal statement is

    WalkWrites r t → Pool r → Frame r t

Induct with the current pool, obtained at every predecessor by
`WalkWrites.preserve`. A read changes no memory. A cursor write is at
frame j + 24. For a store, use the installed start and the exact count to
bound the slot with room inside the allocation. Apply store_mem_at outside
the frame header, packet and allocated list. For tips use OUT and END,
and for a long internal batch use START and STOP, bounding the entire
output by 0x4d7210. Node writes are inside [0x92000,0x9ee00), and
the packet is inside [0x2000,0x2060). For short returns split on InMemory.
Outside use steps_outside. Inside, both halves of the aligned word avoid
the changed node fields and output pointer because all interval endpoints
are multiples of eight. Recombine by mem_of_halves.

Initialize from the loaded heap and compose the two frames. Each listed
startup word is low, both bitmap regions and count arrays are in the middle
interval, and high data is in the last interval. LOG, seed words and the
entire boot span follow by specialization. The stack register requires a
separate argument since WalkWrites.read allows arbitrary register changes.
