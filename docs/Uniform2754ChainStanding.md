# Uniform2754 shared assignment

The numerical lead is primary. The second session is service. Work in this directory in the same checkout. The user wants both sessions to continue through the full proof without relaying routine messages. This file and the local mailbox are for that purpose.

## Service owns the remaining nonnumerical proof

Read the final handoff in Uniform2754ChainServiceStatus.md and the current Uniform2754ChainServicePhysical.lean. Start by listing the actual fields of Shared and Account with their dependencies. Verify existing providers and use them directly. Keep one canonical choice of packet, domain, answers, marks, coins and reward across all obligations.

1. Construct the shared finite domain and common coins. Prove the missing-pair bound for Account.missing on the actual packet draw.
2. Discharge Account.transport by connecting the installed experiment, physical comparison and retry terms.
3. Discharge Account.main and Account.rare using the same data. Integrate all remaining fields of Shared. Resolve newly exposed dependencies too.
4. Produce and check a theorem for the actual program leaving only the named numerical inputs. Report the exact type and axiom audit to primary. Continue through wiring in the actual numerical inputs as they arrive. Coordinate ownership of the final import before writing it.
5. While numerical providers are still open, proactively take separable supporting work. Audit the final import closure and program, theorem and size requirements, prepare a reproducible clean replay manifest, then request tasks from primary. Look for missing obligations in the final assembly. Use the mailbox before editing files owned by others. If waiting for a dependency with no other useful work, wait on the mailbox in repeated intervals. A quiet mailbox is not completion.
6. Own the implementation for the current 2,754-byte candidate. Check reuse against the current parameters, build the generator and verify admission, refinement and cycle limits. Report feasibility issues early. Keep the other proof tracks moving in parallel.

Use up to three parallel subagents on independent open tasks. Keep integration and a separate task yourself. Resume or reassign workers when a subtask finishes. When blocked try independent approaches, send the exact blocker and continue other work. No stopping after a milestone or because a worker finished. Finish when the combined theorem and checks are complete and both sessions agree, the user stops work, or a hard external blocker prevents any further progress. Do not submit externally.

## Coordination

Use python3 -B Uniform2754ChainMailbox.py service check before starting and after each check batch, at least every few minutes while active. Use service send "message" to notify primary, service ack ID after recording a received request, and service wait 90 when waiting. Primary uses the same commands with primary in place of service. Messages persist in .chain-mail until acknowledged. Ack means received. Send results separately. If a handoff is unacknowledged after several minutes, check the status file and continue independent work. Keep the current assignments, evidence, unresolved fields and next actions in Uniform2754ChainServiceStatus.md. Send primary a receipt on startup, then milestone reports, dependency requests and blockers. Re-read the board on restart. No automatic wakeup of an ended chat is available through this script.

Use `python3 -B Uniform2754ChainMailbox.py service status` to inspect both queues and the time since each session last used the mailbox. A stale timestamp may mean a long check. Consult the status notes before reassigning work. Status reads leave both timestamps untouched.

## File boundaries and checks

Service writes Uniform2754ChainService* only unless coordinated. Primary handles numerical estimates, shared files, the workbook, publication and Git. Avoid changing checked interfaces silently. Use LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh MODULE_STEM for one check per worker. Log peak RSS. Treat 11 GiB as a scheduling threshold. Keep below 15 GiB. No sorry, native_decide or added axioms. Report only successful checks on current file hashes. Prioritize proof completion and tightness over runtime tuning. Preserve an explicit inventory of outstanding assumptions.
