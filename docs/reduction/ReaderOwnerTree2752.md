# Read each path in the live owner tree

W21.178 at c6384572c transcribes the TreeEq definition and first
induction of AuditReaderTicket2752 at bbab84d69, used by
NonceOwnerMenu2752. In A5.OwnerRead set ptr s (b :: bs) to a
left fold over bs starting at x17 for false and x18 for true,
taking the indicated component of Lower.children at each bit.
The empty list is excluded. Define

~~~lean
def TreeEq (D : ℕ) (s t : MachineState) :=
  ∀ w : List Bool, 1 ≤ w.length → w.length ≤ D+1 →
    ptr s w = ptr t w ∧ s.getMem (ptr s w) = t.getMem (ptr t w) ∧
    s.getMem (ptr s w+8) = t.getMem (ptr t w+8) ∧
    Lower.children s (ptr s w) = Lower.children t (ptr t w)
~~~

Symmetry and transitivity are componentwise. Appending one bit
to a nonempty path reads the corresponding child by foldl_append.
For an OwnerView with h.count = 2^(D+1), show that each path
of length k in [1,D+1] gives At A c n (ptr s w) for some n in
[2^k,2^(k+1)). For one bit use first or second. For k+1 bits
extend the witness on the first k by At.pair with view.lane.
The index is below h.count because k ≤ D. The doubled index
or its successor has the required bounds by pow_succ.
