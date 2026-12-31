# W19.54 Compact the SmallReplay slots once before the 45 moments

In Uniform2754.Small.Packed.Dense at 315d20a4c keep the input planes
and the checkedPlane interface unchanged. Use a second plane solely
for replay. Each field has base B = 2^96. Define

    compact 0 p = 0
    compact (n+1) p =
      let a := p % B
      let t := compact n (p / B)
      if a = 0 then t else a + B*t

    scan 0 p f = 0
    scan (n+1) p f =
      if p = 0 then 0 else f (p % B) + scan n (p / B) f

The scanned values are integers. The target statements are

    theorem scan_compact (n p : ℕ) (f : ℕ → ℤ) (hf : f 0 = 0) :
        scan n (compact n p) f = ∑ i ∈ Finset.range n, f (slot p i)

    theorem evalSparse_eq {L : ℕ} {p q : Plane}
        (h : ∀ x < L, ∀ y < L, q x y = compact (L*L) (p x y))
        (k m : ℕ) : evalSparse L k m q = evalPlane L k m p

Here evalSparse is the same outer two isum loops as evalPlane with
body scan (L*L) (q x y) (value k m). Prove the first equality with
the stronger statement allowing any scan fuel r ≥ n. At n = 0,
compact returns zero and scan vanishes for all fuel. In the successor
case, write a = p % B. In the original sum split off index zero
and use slot p (i+1) = slot (p/B) i by shift composition. If a = 0
the head vanishes by hf and the induction hypothesis applies with
unchanged fuel. Otherwise the compact result is positive, its low
field is a by a < B, and its quotient is the compact tail. One scan
step gives the head plus the induction hypothesis at r−1. This also
covers inputs with high garbage beyond the first n fields.

For the second equality rewrite both outer loops by isum_eq and
apply sum congruence twice. Substitute h. The first lemma applies
since value k m 0 = 0. To flatten the old inner pair, induct on
the number z of completed rows. Their sum is the sum over range
(z*L). Adding the next row extends it by the terms at z*L+w for
w < L by Finset.sum_range_add. Take z = L. No positivity requirement
on L is needed. Replace only evalPlane in replay and rewrite back
by this theorem before applying recover, preserving bounded and lift.

Generate q as literal arms via eval% compact on the existing data,
using W19.53's arm set and zero default. Check the finite equality
h separately once per table by kernel reduction over both ranges,
including defaults. Never trust the generator or a predicted support.
Use the same nine k checks with 9−k moments each. Avoid unfolding
compact again at every moment.

## Support and pilot

For id weights each alphabet word v contributes its multiplicity at
each coordinate choice vᵢ or L−1, with sign (−1) to the number of
last coordinates. Indeed the prefix indicator in one coordinate is
one from vᵢ+1 through L−1 and zero outside. Its forward subtraction
gives −1 at vᵢ and +1 at L−1. Multiplication across four coordinates
gives the stated sign. At any fixed point the sign is independent
of v, so the support is the union of these choices. In a checked
slot the zero-weight branch of agrees forces the whole field zero.
A nonzero weight forces a nonzero field by signed agreement. Thus
payloads cannot change the predicted support in accepted data.

Run python3 -I -B docs/reduction/scripts/ReaderSmallSparse2752.py.
The pilot checks the support independently by four prefix differences,
then checks compaction and order with unique synthetic low tags. It
does not compute evaluateList or certify the actual payloads. The
six support sizes are 961, 1187, 1187, 1187, 2338 and 1974. Across
45 moments the dense 1,593,450 slot visits become 397,530 nonzero
visits plus at most one stop per plane per moment, after a one-time
35,410-field check. The nonzero powers are unchanged. Pilot digest
cad5b2fd647794b065acb241998942dba7f86784e8f25738ac5c27453121efc4.

Model +12000 B for generic proofs, generation and finite checks with
W19.53, 0 μG and zero CPU credit pending a paired timing. This is
separate from W19.01's checkedPlane weight proof. Measure elaboration,
kernel, memory and axiom prints including generation and the finite
bridge. Kernel caching of zero fields may already save substantial work.
