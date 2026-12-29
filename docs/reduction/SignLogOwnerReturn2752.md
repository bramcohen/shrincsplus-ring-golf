# Successful owner return at 2,752

## Approach

After a successful owner callback, both the original and log images
skip the changed failure jump. Use the checked control method of
SignLogPackControl2752 on the rest of the path to the packer. This
permits reuse of the existing path, opening and valid digit proofs.

## Estimate

For height h the old path uses at most 670h + 6 steps. Opening ends
after 381 more. The valid pack body takes at most 80435 through its
return. Add three for the pending halt and one for execution.
The allowance through the pending halt is 670h + 80825 steps.

## Proof

The three path intervals begin at 0x71a4, 0x725c and 0x7314, ending
just before 0x7244, 0x72fc and 0x74ac. The last includes the opening.
The division helper is in [0x151c,0x1564). Retain a link to a path
instruction while in division. Each call into division establishes it.
The packer call sets the link to 0x74ac. The only additional destination
is rejection at 0x136c. Its three cycles cannot accommodate a path to
the pack status check, where at least four cycles remain. Thus an
ordinary path ending at that test transfers without crossing rejection.
The success dispatch can be removed from the old path and prepended
on the log image because each of its three executed words agrees.

## Dispatch checks for the failure log

For a zero return the last jump is at the resume address plus 16.
The three displacements are 0x1b48, 0x1a90 and 0x19d8, respectively.
Adding them to 0x71a0, 0x7258 and 0x7310 gives 0x8ce8 each time.
The first word there is 0x81013383, a load. Thus the issued test is
false independently of register contents. This check concerns only
the local branches, with no assumption about total execution time.

## Local refusal

The callback can stop with status four. The subtraction and taken
branch at the local stop skip to offset 84. The three instructions
there clear the status, load the saved return address and return.
None of these five instruction addresses is an owner stop. Each
refusal therefore supplies a five-step prefix ending in an ordinary
zero return. The failure jump adds four steps, giving nine in all.
The other run may already have returned zero. Budget these prefixes
independently because the two refusal counters may differ.
