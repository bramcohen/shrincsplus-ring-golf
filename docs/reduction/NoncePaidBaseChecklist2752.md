# Checklist for ReaderConcretePopulation2752 and dependent signatures

The supplying module is Uniform2752NoncePaidBase at
d483a0a17f1554d25a8abfa9dc382305693c0d35. The argument is in
NoncePaidBase2752. VM build and audit are pending.

- [ ] Import Uniform2752NoncePaidBase. Put
  `(input : ShrincsGolf.Input legacy2752.sizes .sign)` before sel in the
  spec. Use the same input in the selector, panels, kernel, rows and
  downstream winner installation. A function of a and Q alone loses it.
- [ ] Set D = domain a Q, hb = bank a Q and
  `C := Uniform2752.Reader.PaidCylinder.paidBase hb input`.
  This is already a Calls D. paidBase_fixed proves that applying
  paidFocusedCalls to this base and input gives C again.
- [ ] Use `forwardLeaves D hb C`. For the selector predicate and tag
  inputs pass functions of raw and secret, as in ReaderMeasureMask2752.

      W2752 (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
        (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C)

      tagInputs2752 D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
        (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C) hb C sel

- [ ] For a single row use Ut₀ hb C, Us₀ hb C, Ub₀ hb C and Uo₀ hb C
  directly. paidBase_ft, paidBase_fs, paidBase_fb and paidBase_fo
  supply the four facts on these exact rows. paidBase_covers supplies
  physical HT3 selection.
- [ ] Update the reused C, F and tg abbreviations, all repeated sel and
  panels binders and ReaderInstalledSuffixBill2752. Share the revised
  signature for porting the two downstream winner spec modules.
