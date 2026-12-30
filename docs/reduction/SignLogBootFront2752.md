# From the first boot endpoint to the first scan

## Approach

Run the interpreter with both 0x11cc and 0x1238 as stops. Require that
the endpoint is 0x11cc. This condition records which stop was reached
first. An exit link alone does not determine that order.

## Estimate

After 0x11cc there are 21 resume instructions, six restore instructions
ending with a jump, and one taken branch at 0x1368. They consume 28
steps, ask no hash queries and first reach 0x1238 at the last transition.
The branch is taken because the initial counter is zero.

## Proof

A prefix stopped at either of two conditions is a prefix for each
condition separately. The same argument transports the query list.
At the first stop the 0x11cc interpreter therefore returns the joint
endpoint with the same cost. Continue the 0x1238 prefix by the two
ordinary blocks and the branch, computing the additional cost exactly.
When the initial trace consists of common queries, this produces
Started at the explicit first scan state. The boot frame, marked pair
and saved memory then give Front. The first-stop order, common-query
condition, boot state and available fuel are separate hypotheses.
