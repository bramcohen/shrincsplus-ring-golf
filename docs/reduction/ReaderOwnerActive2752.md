# Apply one ordinary success to both reached receipts

W21.195 at b3eb2ffad combines ReaderOwnerFocused2752,
ReaderOwnerCarry2752 and NonceMixedAlignment2752 at c58949ece.
For fixed s and D retain the ordinary success premise at a
reached active receipt. Use

~~~lean
def ActiveObservation (s : Source V) (p : P) (y : ℕ) : Prop :=
  ∃ b input U (e : Count.Snapshot p),
    LocalSeek p y b ∧ Stores.Menu.High (initialState legacy2752 .sign input) b ∧
    Ordered.observed p (ordinaryZeros s.seed s.hash p) s.hash b U = some e ∧
    ∀ o t i, e.present o t i → ExaminedRank s.menu s.seed s.hash p o t i
~~~

The input to the reduction gives this at the actual place and
owner carry of a reached kept receipt with its Calls. Obtain
activity by Receipt.At.active. For a second receipt at the same
key, Shared.place and ownerCarry identify the LocalSeek parameters.
Keep b, the high proof, e and all examined ranks fixed. Apply
Receipt.At.focused twice and Shared.alignedCells. This proves
ReachedPaidCells, so Reached.paidCatalog supplies CatalogProof.
The observation remains a hypothesis only at a single active
receipt, with no pairwise comparison obligation.
