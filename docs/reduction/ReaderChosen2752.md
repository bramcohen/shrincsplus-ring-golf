# Specialize the Narrow root proof at the existing chosen predicate

W21.88 is a repair for the dependency issue W21.87 identified.
It instantiates S11 of ProductTrades2752 at 274ff40cd, taking
no second credit. Use the S dispatch sources at 6263f64d0 and
the retained33 and redirected7 definitions of ReaderTrimUses2752
at 408907efb. The existing consumer already implements the scalar
alternative. No new aligned-table estimate is needed for columnsD.

## Boundary lemmas

These statements use the current chosen and columnsD in
Uniform2752ColumnsCellData with the Product namespace open.
The first three apply before or after the specialization.

~~~lean
namespace Uniform2754.ChainDetailed.Product.Columns
open Short2755.Primary.RootGame.Alias29
open scoped Classical

theorem chosen_iff_retained (k : Fin 3) (i : Fin 28) :
    chosen k i ↔ retained33 k i

theorem columns_redirect (rc : ∀ k i, chosen k i → RootCostV k i)
    (k : Fin 3) (i : Fin 28) (h : redirected7 k i)
    (he : (k,i) ∉ (∅ : Set (Fin 3 × Fin 28))) :
    columnsD rc k i he = (Reentry.ScalarCell.scalarCell k i).toV

theorem columns_keep (rc : ∀ k i, chosen k i → RootCostV k i)
    (k : Fin 3) (i : Fin 28) (h : chosen k i)
    (he : (k,i) ∉ (∅ : Set (Fin 3 × Fin 28))) :
    columnsD rc k i he =
      productCellDataVV2 k i (chosen_not_aligned h) (rc k i h)

end Uniform2754.ChainDetailed.Product.Columns
~~~

The first statement is definitional. For the second unfold
chosen and redirected7. The two index intervals at k=0
are disjoint and so are the ones at k=1. Use the negative
dependent-if equation of columnsD. For the third use the
positive equation. Proof irrelevance identifies the proofs
of chosen inside the two arguments. These arguments do not
depend on the value of productPage off the chosen domain.

## Changes on a submission branch

1. In CellsAll replace the body of isProductCell by the
   two explicit intervals of retained33. Put those intervals
   here, without referring forward to Columns. Keep alignedCells
   as the complement and not_mem_alignedCells_iff by double
   negation. Prove isProductCell_bounds from the stronger
   lower bounds 9 and 12 and the upper bounds 27 and 25.
   The old version of trim_partition describes the old domain
   only. Do not install that statement against this new body.
2. Thin productPage, productExactOffers, productGuard,
   productScalar0, productValT and productRad to the retained
   pairs, preserving each selected branch and the final
   catch-all. Only the four width-32 arms are removed from
   productScalar0. Keep productL defined from the new functions.
   In productGuard_nonneg the seven newly defaulted cases
   use reflexivity of 0 ≤ 0. In productOffersOK,
   productReceiptV2 and productCellScalar_ok unpack k and i,
   reduce membership to the new two intervals, substitute
   the width index and enumerate the load index inside that
   interval only. Each remaining cell theorem still fits
   because all the data matches reduce at those concrete
   indices. Replace old explicit changes to the 40-cell
   proposition throughout these proofs.
3. In ScalarCellsA through E retain the 33 actual cuts. Remove
   the special model_bank_6_16 in ModelCongr while keeping
   Model.congr_supported_le and Model.congr_supported. In both
   versions of RootCostV2 omit 7,8 and in both versions of
   V3 omit 9,10,11,26. Preserve the quota and bank lemmas
   used by the surviving narrow cases. Drop the load-six
   conversion, checks and comparisons in V4 and V4N. Do
   not remove a generic lemma with another use. Synchronize
   the axiom reports with the remaining declarations.
4. In V5N keep the old type of rootCostV_chosen with the
   narrow rank instance. Unfold Columns.chosen, unpack both
   Fin indices and split the disjunction. After substituting
   k.val, enumerate i.val=8…26 and 11…24 respectively. At
   each leaf apply the existing narrow theorem for load
   i.val+1 at that width. This gives exactly 19+14 cases.
   The intermediate rootCostV_product is unnecessary when
   unused. If retained, its new premise is equivalent to
   chosen. In the broad variant apply the same restriction
   if that variant is also built.
5. In Columns the proof of chosen_not_aligned still holds
   by unfolding the identical interval formulas. Its use
   in columnsD follows the boundary lemmas above. In
   security_images2752_rankStep the second argument of
   security_images2752_rootCostV remains the specialized
   rootCostV_chosen. Leave R, hM1, hH1 and hkg unchanged.

The new alignedCells has 51 entries. It is an internal
complement used to restrict the Product constructors. The
set argument implicit in the domain of columnsD remains
empty. Do not claim the old statements specialized to the
44-element complement as consequences of the new 51-element
ones. If other consumers need the old 40 cases, keep that
version outside this chosen-only route.

## Check

Run python3 -I -B docs/reduction/scripts/ReaderChosen2752.py.
It verifies the 40-to-33 set difference, the six arm domains,
the 198 selected right-hand-side tags and the ordered original
40 narrow proof calls. Digest of selected branch records
e8b25048ceca1575f24c0c916262011a859f12e7883f613740087acad0cbc136.
This is source inspection. The changed narrow consumer and
any further transitive users need queued validation.
