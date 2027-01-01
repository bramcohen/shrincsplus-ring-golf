# Generated Product cell bounds

Use the common namespace of ProductLeast. The only inputs select the
width and the cell. Put q = i.val+1 and u = Event.width k. The data
are StepsR.Narrow.cellDataC_of_exactCell using low, stack, radii,
row, O, G and page as in ProductPhysical and ProductLeast.

```lean
noncomputable def cell (k : Fin 3) (i : Fin 28)
    (hk : k.val = 0 ∨ k.val = 1) (lo : 2 ≤ i.val + 1) :
    Reentry.CellDataC k i

theorem bounds (k : Fin 3) (i : Fin 28)
    (hk : k.val = 0 ∨ k.val = 1) (lo : 2 ≤ i.val + 1) :
    let D := cell k i hk lo
    Reentry.tableRead Load.linearFee k i ≤ Reentry.repairRate k i + Load.unitCap k * D.meanRoot ∧
    Reentry.tableRead Draw2754P.trueDirectFee k i ≤
      Reentry.repairRate k i + Load.unitCap k * D.feeRoot ∧
    Reentry.rd k i Draw2754P.ordDiag ≤ Load.unitCap k * D.diagRoot
```

The upper range is i.isLt. The scalar checker holds at the canonical
width from generated_ok and the six signed planes give low_ok. Apply
quota_ok with the two range inequalities. For the actual offers apply
valid. Give the generated receipt and guard_eq, then both supported
offer identifications are reflexivity. Apply cellBounds_of_exactCell
with exactly these witnesses, so all three roots are those of cell.
This closes the comparison against mathematical roots. It does not
bound those roots by the numerical spreadsheet entries.
