# Storing the eleven selection tables as term lists

This addresses 3.2.3.2.5 and the size gate. Use the definitions in [SelectionCheck](https://github.com/bramcohen/shrincsplus-ring-golf/blob/e9265d769/src/Uniform2752RetainedSelectionCheck.lean) at e9265d769. There is no pricing change.

## Exact factorization

For a list of terms T define its projected list to contain (expo J,v) in order for each (J,v) of T, keeping duplicates. For a requested k, filter this list by k ≤ K coordinatewise. Output the following pair for every surviving entry (K,v).

    (v × 65536^(4−sum K) × ∏ᵢ choose(capacity(peak K,i)−kᵢ,Kᵢ−kᵢ), K)

Use the same natural subtraction as coef. This is entriesOf T k. Indeed toCounts (expo J) = Later.vector J by toCounts_ofFn. Substitution in waysFast and coef gives the displayed expression by commutativity. Both filters branch on the identical comparison. List induction proves equality, including order and multiplicities. Map over comps 8 4 to obtain the whole table. One may precompute the lists of surviving ordinals by shape whenever the ordered shapes coincide. The weights still depend on the coverage.

## Exact check on the stored data

The eleven coverages 206,207,208,209,211,214,217,220,224,225,227 at e9265d769 have 495 requested vectors each in the same order. Their zero rows have lengths

    398,398,398,403,403,403,408,408,429,429,429.

For a reproducible reverse check, read the ordered (coefficient,K) list at k=0. The comparison passes for every term there. Divide each coefficient by 65536^(4−sum K) times the product of the eight capacity binomials at k=0. Each divisor was positive and every remainder zero. For each requested k regenerate the list above and compare both components in order. All 5445 lists, including the empty ones, matched exactly, with 43990 entries in total. This check used W=(2,129,65,33,17,9,5,3), subtracting 2^(r−i)−1 only when 0 < i < r, with r the largest occupied index or zero.

The inverse division is a diagnostic. For a Lean consumer prove the projected list equals the projection of the actual polynomial for each coverage. Then apply the list equality above. No division theorem or positivity premise is necessary in that direction. Keeping the generic comparison as a table equality allows use of selection_of unchanged. It does require measuring whether regenerating the rows separately per endpoint is affordable.

## Fixed-width source estimate

The union contains 1983 distinct v values of bit length at most 81. Number the dictionary by increasing value. Store the 11 list lengths in nine bits each. For each of 4506 terms store its dictionary index in eleven bits and its position in comps 8 4 in nine bits. All shapes checked have eight coordinates summing to at most four. The recurrence for comps lists each such vector exactly once by splitting on its first coordinate. Thus the stored position is well defined and below 495. For the three sequences pack fixed-width fields low first and take consecutive bits by right shift and mask. Euclidean division and the field bounds recover the original fields even if a leading zero is omitted.

    ceil((1983 × 81 + 4506 × 20 + 11 × 9)/4) = 62711 hexadecimal digits.

The current eleven SelectionTab modules total 2119663 source bytes. Allowing 32 KiB for declarations and the generic decoder would give 95479 bytes, saving 2024184 bytes on this component. With the gate inventory convention of [HeavyGateEstimate](HeavyGateEstimate2752.md), that leaves 12599222 bytes including the projected H3 wiring. This remains over the proposed 4718592-byte heavy allowance. A simpler control stores the 4506 weights directly in 81 bits plus nine bits per shape and the same lengths, giving 101410 hex digits. This avoids the dictionary lookup. Try that representation first if the extra 38699 source bytes are available.
