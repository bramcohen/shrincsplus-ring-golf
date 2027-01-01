# Prefix to a retry handler

## Approach

Use the same row for the interpreter stop, status dispatch, and failed
stage. Keep the prefix length independent of the local return length.

## Estimate

Add four steps for a zero result at the caller or nine for status four
at the internal test. The limit for these prefixes excludes the subsequent
45 instructions for recording and restoring the retry.

## Proof

Each local suffix preserves the stack register and every memory word.
Compose the prefix with that suffix, carry the lower frame through the
memory equality, and identify the failure address by cases on the row.
