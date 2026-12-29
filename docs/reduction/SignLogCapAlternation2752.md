# Matching a bucket sweep with alternating discovery

Assume the two labels agree exactly when their tags coincide. The even
half-step uses the bucket of the first j right labels. The odd half-step
uses the bucket of the first j+1 left labels. The new label is always
placed in the proper left or right limb position before packing. If the
side is exhausted, its optional read contributes an empty list.

The two equalities reduce Rounds to sweeps in FIFO order. The check
compares the bucket implementation to an independent direct pair
enumeration for all four root moduli, including unequal lengths.
