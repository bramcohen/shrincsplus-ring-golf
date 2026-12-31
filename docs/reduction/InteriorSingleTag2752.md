# Single-coordinate interior advances after T10

Use the same 9704 cases as LowBillDimensions and the dense **scalar**
advRow model of NonceTimeCuts2752 T10 at 5a25dd03a. This implements
a property also exploited by the packed Python Cheap.advance. It
cannot be credited against an evaluator already using that property.
The guard and tariff profile do not change.

In Uniform2752InteriorBandValue write

    def single (l r : Vec) (row : List Entry) : Nat :=
      row.foldl (fun s e =>
        let a := (at0 l e.h).1
        let b := (at0 r e.h).1
        s + (if b ≤ a then (e.x+e.z)*a + e.y*b
             else e.x*a + (e.y+e.z)*b)) 0

    theorem diagonal (l r : Vec) (row : List Entry)
        (h : ∀ e ∈ row, e.a = 0 ∧ e.b = 0 ∧ e.t = 0) :
        advRow l r row = (single l r row, single l r row)

    theorem oneChild (l : Vec) (row : List Entry)
        (h : ∀ e ∈ row, e.x = 0 ∧ e.y = 0 ∧ e.z = 0)
        (v : ∀ p ∈ l, p.2 = 0) :
        advRow l l row =
        (row.foldl (fun s e => s + (e.a+e.b+e.t)*(at0 l e.h).1) 0, 0)

For diagonal induct over consumed entries with equal partial accumulators.
Both old contributions vanish. Distribute the sum on the larger child
using the comparison indicated, including equality on the left.
For oneChild maintain the scalar fold and zero. Every second child
coordinate vanishes even at an absent index. Both maxima reduce to
their sole argument. With the hypotheses of diagonal and l=r use
the same one-product formula with x,y,z and copy the output.
Rounding preserves both diagonal and zero-second forms. In mixRow
the sum of diagonal pairs multiplied by the same weights remains
diagonal, so compute one coordinate. Materialize both outputs at
the interface. No change to the order of addChange or the final zip.

## Why the hypotheses hold

For the first admitted cap of each date and branch the predecessor
sentinel gives lo=0 even at width 16 block zero. In Core.cell only
tag 1 is updated, hence the initial zero first accumulator stays zero.
Core.core emits no row for it. TailCell likewise emits only tag 1.
In Matrix.coreParts and tailParts, unit6 then has index 3, 4 or 5.
Filtering and add6 in gather preserve the three leading zeros.
This works for plain, forced and free operators, including pending
changes, without any equality of incoming vectors. Thus diagonal
applies throughout that case.

For a positive predecessor at blocks 10 and 9 both caps coincide
at the positive last exit limit. The admission tests in cell and
tailCell imply the exit count is at most lo. Only tag 0 survives
and the same argument gives three trailing zeros. There is no
local change or first block here since j+6 ≤ 33. The terminal
second components are zero by construction. At 10 the only keys
are 0,4 in the child map. At 9 they are 0,2,4,6. In both cases
the odd key is absent and advance falls back to the left vector.
Apply oneChild twice, since rounding preserves the zero. For a
zero predecessor use the diagonal one-child formula twice instead.
Check the cap and shape conditions on the actual input constructor
or retain the general path if a condition is unavailable.

## Cost in the ranking

Run python3 -I -B docs/reduction/scripts/InteriorSingleTag2752.py.
Output SHA256 b0f57785288c2dc9a1972930a38208d73911f016fbc3a5bdd87f815123e17803.
For the dense T10 model of six products per visit, the last two
blocks save five on 2911200 visits. Earlier diagonal blocks save
four on 15749500. Mix saves one on 1617850 positions. The remaining
23987796 visits keep T10. At 10 μs per two-pass product, gross
791.71850 CPU s less another product per specialized entry for
dispatch gives 605.11150 s incremental. Keep the T10 overhead too.
Two extra products per specialized entry instead give 418.50450 s.
The new G5 scenario is 3877.46515 − 852.97 − 605.11150 = 2419.38365 s.
This assumes dense scalar traversal, including the 13-way mix
allowance. Reprice actual sparse visits before booking any saving.
Budget 8000 B for tag transport, 5000 for fold lemmas and 3000 for
dispatch. No new physical pricing premise.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.4 W17.ST | 3 | astra-w17 | InteriorSingleTag2752 dense sensitivity after T10 | 0 | +16000 | −605.11150 |
