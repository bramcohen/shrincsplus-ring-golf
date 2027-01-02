# A closed machine state cannot be Ready

For any image and fixed hash, a completed `execute` returns the state at its
terminal instruction. Restarting the interpreter from that state with any
positive fuel is terminal again. Prove this by induction on the original
fuel. At zero the original result is unfinished. At positive fuel, a
successful ordinary instruction or valid hash invokes the induction
hypothesis on its continuation. Charging cycles and compressions changes
neither the continuation's exit nor its machine state. The remaining
branches are missing instruction, failed ordinary step, halting ECALL,
rejected hash ECALL, and unsupported ECALL. Each keeps the current state,
and its evaluated one-step equation gives the same terminal branch when
restarted from that state.

In the signer, `LogCap.call` gives a successful scan execution from every
state satisfying `readyOf`. The first thirteen instructions from that
state end unfinished after the scan hash, by the same local calculation
used in `liveScan_boundary`. If a global run were closed at a Ready state,
its restart would be closed after thirteen instructions by the preceding
induction. These two exit tags are incompatible. Thus `readyOf` itself
implies that the global run is open at the given time.

Apply this to `no_ready_after_paid_reject`. The latter requires the run to
be open at the candidate time. A supposed Ready supplies that condition,
so the conclusion excludes Ready at all candidate times from the start of
the scan-free rejection prefix, including times when the signer has already
exited. This supplies the unconditional local exclusion in
`InstalledSharedStages` on the physical final-level HT miss branch.
