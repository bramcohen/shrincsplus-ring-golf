# Selected tickets with a single handoff

| ID | Stage | Owner | Evidence | μG | Layout B | Seconds |
|---|---|---|---|---:|---:|---:|
| W17.IST | 3 | astra-w17 | InteriorScaled at d0c8e484f, physicalJoint at 5efba78c4 | 0 | 0 | 0 |

This is a conditional bridge. No savings assumed. Use grouped_pair exactly
as stated in InteriorScaled2752. The following specializes its source and
group key in the namespace of ticketJoint.

```lean
def bandKey (k : Fin 3) (q : ℕ) (c : Case) := (c.2.1, previous k q c)

theorem grouped_tickets {cs : Fin 3 → ℕ → ℕ}
    (data : ∀ (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val+1),
      ∃ (rate : ℕ) (cost : ℕ × ℕ → ℕ),
        let q := i.val+1
        let S := fromTickets k q lo i.isLt (menuAt q rate)
        let C := cases selected k q
        let key := bandKey k q
        (∀ g ∈ C.image key,
          (∑ c ∈ C.filter (fun c => key c = g),
            avg (fun a => avg (S.family.toPaths.sched selected c a))) ≤
            handoff * ((cost g : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200))) ∧
        W k q * ((∑ g ∈ C.image key, (cost g : ℚ)) /
          ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ cs k q)
    (total : tickSum cs ≤ 2220768243) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2
```

Apply physicalJoint's joint_of_rows with the identical helpers, spill
and tick_total. At each of the 75 pairs take the given common rate and
costs. The actual thinned ticket menu has the legality and clipping
witness of menuExact on the event. Use grouped_pair with that source.
Multiply the pair cap by nonnegative handoff and use transitivity.
The strict sum 2220522489 fits the existing tick_total premise.
Group payments and the numeric caps remain caller obligations.
