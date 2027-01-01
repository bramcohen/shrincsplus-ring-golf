# Removing paid progress from the upper row

Let LaunchSupply sk m mean that for every hash h and successful top pair p there is a tree with LogCap.Ready at indices (0,0), mark p, and state evalWithAnswerFn h (launch sk m). This is the only initial condition needed in the upper construction.

Given a witness of BootProof.Returned for this hash and pair, take Returned.boot. Its frame, room, safety and span supply BootFrame.front, hence startup equals the restricted launch. Use boot_before_scan to transport the frame and zero pads to bootRun. The root size bounds and stored tokens complete the Carry component. Apply boot_front at the initial log and bitmap and rewrite startup to launch. The same argument uses just the first four fields of a BootPaths witness.

The carry proof uses this Ready directly. The order proof uses top_prepared on ht2 and prepared on the other layers, each from the same Ready. Their first digit is always zero. This is exactly the second half of row_prepared. Nothing in these implications consumes a paid continuation. Consequently a successful-root Returned supplier and OwnerRows suffice for rows_of_owner, matching the new interface of actualCoverOfReturned.
