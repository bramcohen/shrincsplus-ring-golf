# Removing fitting keys from a finite family

## Approach and estimate

Factor the finite argument of ReaderSevenCore2752 out of the
installed reader. The estimate is one module. Each key has its
own rational capacity. Its answer type is finite, but no
enumeration of keys is used. The result concerns positive
nonsignalling copies after restricting to that finite set.

## Worked argument

Fix an active set A. A subset S permits extension if for every
valid answer table U one can choose a valid table V hitting
every copy outside S in A and preserving every hit of U in A.
Start at A with V equal to U.

Suppose the distinct answers appearing at a key k on S fit
its capacity. Change U only at k, using those answers. This
hits every copy incident to k in S. Every hit on other copies
in S survives, since its witness used a different key. Extend
this modified table using the old property of S. The resulting
table proves extension for S with all copies incident to k
removed.

Minimize the exact cardinality among subsets permitting
extension. At a key appearing in the result, removal would
strictly decrease cardinality, so the number of distinct
answers there exceeds capacity. A copy without any incident
key cannot be removed by this operation.

Finally a deletion D within S is feasible on S exactly when
the same deletion permits coverage on A. To extend, feed the
table covering S outside D through extension. For the converse,
restrict the coverage statement to S. There is no change to
the deleted set or to any weight assigned to it. The existence
of a sufficiently cheap deletion on the installed set remains
a gap.
