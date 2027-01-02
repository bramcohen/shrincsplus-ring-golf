# Checking warm-stream tables by index

## Approach and estimate

I counted 5,904 block theorems in 198 stage modules for q from 9
through 19. The stages occupy 1,115,434 bytes on c236f8d965 and
1,131,835 bytes on a9115b5168, measured by adding file sizes.
On 80971278e9 these modules contribute 913,360 S2 member bytes,
measured as in PairedLowProfileSeeds2752. I estimate 500,000 to
650,000 bytes saved by keeping the tables, setup and public stage
statements and removing the intermediate block declarations and
their concatenation proofs.

## Worked argument

For each setup the length is q + 1. A Boolean row test p succeeds
on List.range (q+1) exactly when p k = true at every k < q+1.
Apply List.all_eq_true and List.mem_range. The setup reduces to its
literal q. Enumerate the possible natural indices and check each
closed Boolean assertion by kernel reduction.

For each table v and function f use the existing Stream.mapEq.
Its length premise is a closed check on v. At each k ≤ q check
f k = v.getD k 0. Since k < v.length this is the actual stored
entry. List extensionality gives the desired map equality. The
three functions are the gross eligible charge, gross rejected
charge and pinned bill. The pinning theorem and Saved induction
receive exactly the original equalities.

The stage counts are three widths times six stages times eleven
values of q, giving 198 row proofs. The nine larger values of q
also have three table equalities each, giving 486 map proofs.
The small q = 8 stages do not split their checks and are unchanged.
The reduction has no mathematical hypotheses. Acceptance of the
new checks within the resource limits remains a build gap.

## Checks

I compared the literal index lists in each original row and map
partition with the full sequence from zero through q, in order.
All 684 partitions matched. Only the intermediate declarations
and proof bodies were replaced. I kept the bundle's evaluated
proposals and the main branch's original bank definitions separate.
The measured net source saving by file lengths is 677,880 bytes
on either branch, including the added interval_cases import. The
dependency plan for the 33 width and q combinations resolves.
