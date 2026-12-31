# Common cuts for the installed final dates

Use HeavyEarlyFinal2752 and HeavyFortyTable2752 at aa5d12e5a.
The numerical goal in Ordered.RouteDigits is

```lean
theorem installed_checks :
    ∀ k : Fin 3, ∀ u : Fin 17, ∃ cut : ℕ, ∀ t : Fin 8,
      pairedTicks Packed.bare k (u.val+29) ⟨t.val+36,by omega⟩ cut ≤
        dateCap k (u.val+29) (t.val+36)
```

Use weight W from FinalDate2752 including the unit cap once.
Take the numerator and denominator bit lengths a and b of its
reduced fraction. Choose max(0,min(256,239−a+b)) in integers.
These values agree with the cuts in both deep_final and heavy_review
for all eight dates. The witness at (k,u) is entry u of row k below.
Widths are 16, 32 and 64. Loads increase from 29 to 45.

```
110 112 114 115 117 119 121 123 124 126 128 130 132 134 137 139 141
109 111 112 114 115 117 119 120 122 124 126 128 129 131 133 135 137
114 116 117 119 120 122 123 125 127 129 130 132 134 136 138 140 142
```

The cut formula only chooses the witnesses. Check the original
pairedTicks inequality by kernel decision separately at each triple.
Discharge the date quantifier by eight cases for fixed width and load,
then the 17 load cases for each width, then the three widths. The
witness is selected before the date cases. Apply final_of_paired with
Packed.valid_bare. No new μG, no pooling across dates, and no change
to the nine individual group ceilings. An external transcript match
does not imply the kernel checks fit their memory or time budgets.
