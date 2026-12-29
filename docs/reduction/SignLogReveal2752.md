# Transferring the three reveal loops to the log signer

## Approach

Use the loaded signer's existing symbolic reveal proofs. Check the set of
PCs reachable by ordinary instructions from the three reveal entries.
Branches contribute both targets. A direct jump contributes only its
destination, and an ECALL has no ordinary successor. This allows the
checked region to include code after each reveal without tracking the
loop counters a second time.

## Estimate

The direct successor closure has 304 instruction words in nine intervals.
The check in scripts/SignLogReveal2752.py finds no indirect jump and no
changed word. The three loops cost 563, 342 and 358 steps, followed by
four, four and one instructions respectively to enter the next routine.

## Proof

Check each interval's alignment, unchanged word indices and successor
conditions on its decoded instructions. For a valid fetch, subtract its
interval start and divide by four to obtain the local index. The scan
then gives the required successor condition. Case analysis on the decoded
microinstruction verifies it for each successful ordinary step. Induction
on the installed steps transfers their exact states, counts and costs.
Apply this to the reveal and advance after a successful lower path.
The path itself and the preceding search still require separate execution
proofs.
