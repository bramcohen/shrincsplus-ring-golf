import Uniform2754WorkerProfileFitAll
import Uniform2754OrderedFinal
/-!
UNTESTED (not built by the author).

Piece (60): the `CensusMass` skeleton for Dan, per mass row.

`Link.CensusMass proj (massFn massRows)` says: at every projected cell, every profile `p` of the grid has census at most its
stored mass.  The mass table has 590 rows `MRow` (key `(idx, q, t)`, entries `(recent, high, mid, numerator)`, mass
`numerator / 2^80`).  So the statement Dan's generator has to satisfy is PER ROW:

* `rowMass m p`: the mass of profile `p` in the row `m` (sum of the entries naming `p`, over `2^80`);
* `RowCensus m`: for every width `k` with `k.val = m.idx`, load `e + 1 = m.q`, date `j + 1 = m.t`, `j < 44` and every profile `p`
  of `grid (e+1)`: `census k _ hj p <= rowMass m p` (the census sum is bounded by the booked mass; the mass is a natural
  numerator over `2^80`, so it is nonnegative by construction);
* `censusMass_of_rows`: `(forall m in massRows, RowCensus m) -> Link.CensusMass proj (massFn massRows)`, through
  `covered` (every price-table row has a mass row of the same key) and `List.find?`;
* `endpointPriced_final_of_rows`: `endpointPriced_final` with the single hypothesis `forall m in massRows, RowCensus m` in place
  of `CensusMass`.

So Dan's data lands in one place: `forall m in massRows, RowCensus m`, chunkwise over the 590 rows.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

/-- The mass of profile `p` in one mass row. -/
def rowMass (m : ProfileFit.MRow)
    (p : _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Profile) : ℚ :=
  (((m.entries.map ProfileFit.conv).map fun e => if e.1 = p then (e.2 : ℚ) else 0).sum) / 2 ^ 80

/-- **What the census generator must satisfy for one mass row**: the census of every grid profile is bounded by the row mass. -/
def RowCensus (m : ProfileFit.MRow) : Prop :=
  ∀ (k : Fin 3) (e j : ℕ), k.val = m.idx → e + 1 = m.q → j + 1 = m.t → ∀ hj : j < 44,
    ∀ p ∈ _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.grid (e + 1),
      _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.census
        k (Nat.succ_pos e) hj p ≤ rowMass m p

theorem censusMass_of_rows (h : ∀ m ∈ ProfileFit.massRows, RowCensus m) :
    Link.CensusMass proj (ProfileFit.massFn ProfileFit.massRows) := by
  intro k e j m _ hproj hj p hp
  obtain ⟨r, hlk, _⟩ := hproj
  obtain ⟨hmem, hidx, hq, ht⟩ := lookup_spec hlk
  have hc : (ProfileFit.massRows.find? fun x => decide (x.idx = r.idx ∧ x.q = r.q ∧ x.t = r.t)).isSome = true :=
    List.all_eq_true.mp ProfileFit.covered r hmem
  rw [hidx, hq, ht] at hc
  obtain ⟨mrow, hfind⟩ := Option.isSome_iff_exists.mp hc
  have hmr : mrow ∈ ProfileFit.massRows := List.mem_of_find?_eq_some hfind
  have hkey := of_decide_eq_true (List.find?_some hfind)
  have hf : ProfileFit.massFn ProfileFit.massRows k (e + 1) j p = rowMass mrow p := by
    unfold ProfileFit.massFn ProfileFit.entriesOf rowMass
    rw [hfind]
    try rfl
  rw [hf]
  exact h mrow hmr k e j hkey.1.symm hkey.2.1.symm hkey.2.2.symm hj p hp

theorem endpointPriced_final_of_rows (price : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (a : ∀ m ∈ ProfileFit.massRows, RowCensus m)
    (bound : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.cellWeight k e j * Link.physCost k (e+1) j m ≤
        price k j m.val (if j + 1 ≤ 32 then Uniform2754.OrderedLoad.indexLoad (e + 1) else e + 1))
    (booking : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      1 + ⌈Uniform2754.OrderedSoundSkeleton.orderedO price k (e+1) j m * (1025 * 1024)⌉₊ ≤
        EndTable.endTicks k.val (e+1) j m.val) :
    Link.EndpointPriced :=
  endpointPriced_final price (censusMass_of_rows a) bound booking

#print axioms censusMass_of_rows
#print axioms endpointPriced_final_of_rows

end Uniform2754.PriceBridge
