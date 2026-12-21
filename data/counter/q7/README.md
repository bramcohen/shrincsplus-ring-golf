# Load 7 candidate prices

These are proposal inputs for kernel checks. No price in these files has been
certified. Missing rows have value zero. Integers are decimal.

* `front7.csv` groups the initial ticket maxima by pending count r, capped mask
  cardinality f, region flag, degree x and true count h. The live case uses
  the first missing digit. Due cases allow any missing pivot. The maximum
  covers 2r ≤ c ≤ 5, r ≤ μ ≤ 2r, x+c ≤ 7.
* `rear7.csv` groups final ticket maxima by radius (2 live, 4 due), cardinality
  g, region flag, degree e, true count j and extra count a. The isolated
  limits range through 5 for live and 4 for due. Only the short region is
  needed at this load.
* `group7.csv` gives GroupPrice after summing sparseCell with these envelopes.
  For each front and rear pair sum over 0 ≤ z ≤ min(h,e−a), depositing
  F·G·choose(h,z)·perm(e−a,z)·2^(42·(14−x−e)) at D=x+e−a−z and j'=h+j−z.
  Retain 2 ≤ D ≤ 7−2r, D+a ≤ 7 and j' ≤ 7.
* `panel7.csv` gives the proposed SmallLane.Panel in gridUnit units. For
  each row take the maximum of price 7 r (7−c) s A (G r f) for A ≤ 7−c.
* `caps7.csv` is the output of CounterPanel.caps(7, panel) in the input format
  of entry_panel.py. The seed it produces agrees with CounterPanel.seed.

The front and rear envelopes, RowPrices, PriceSlice, SeedSlice, and counter
steps each require separate checks. The panel and caps do not certify an
allowance in the ledger.
