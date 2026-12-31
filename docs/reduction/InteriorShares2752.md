# Normalize the tickets inside each pair

Use [the pair quota](InteriorQuotas2752.md). No integer allocation proof
is needed for the individual proposals if each group receives its
fraction of the quota, rounded down. Normalize over the actual image of
bandKey, so missing or repeated records cannot create extra allowance.

```lean
def grant {ι : Type} (s : Finset ι) (B : ℕ) (a : ι → ℕ) (g : ι) :=
  B * a g / (∑ h ∈ s, a h)

theorem grant_sum {ι : Type} (s : Finset ι) (B : ℕ) (a : ι → ℕ) :
    (∑ g ∈ s, grant s B a g) ≤ B

theorem grant_iff {ι : Type} (s : Finset ι) (B : ℕ) (x : ι → ℕ) :
    (∑ g ∈ s, x g) ≤ B ↔
      ∃ a : ι → ℕ, ∀ g ∈ s, x g ≤ grant s B a g
```

Write T for the sum of a over s. When T = 0 all grants are zero by
natural division. Otherwise multiply the sum by T. Each term
(B a(g) div T) T is at most B a(g). Their sum is at most B T, so
cancel T. In the forward direction of grant_iff choose a = x. For
positive T, x(g) T ≤ B x(g) by the given total, so natural division
gives the pointwise claim. For zero T, nonnegativity and membership
give x(g) ≤ T = 0. Conversely sum the pointwise inequalities and
apply grant_sum. The assertion is only on the chosen finite set.

At a concrete pair let s be the actual image of bandKey. Choose B
equal to quota k q when W is positive. Use cost = grant s B a in
paid_of_members and feed grant_sum to capped_groups by Or.inr.
At zero W choose B freely and use Or.inl. Thus an exact ticket proof
needs the member bills alone, including a check against the grant
where the bill uses a separately computed integer x. All grants use
the same denominator T. Keep handoff outside the allocation.

For compact proposals at B > 0 try a(g) = ceil(2^b x(g)/B).
If T ≤ 2^b then x(g) T ≤ B a(g). If T vanishes then x vanishes
on s as well. Hence these proposals suffice whenever there is enough
slack for the upward rounding. In particular for n nonempty entries
the test succeeds if 2^b (B − ∑ x) ≥ n B and ∑ x ≤ B. Increase b
on failure, falling back to x itself if necessary. None of these
proposal heuristics enter the proof of grant_sum.

## Direct scaled consumer

On InteriorQuotas at dfd1a2fcb, import Uniform2752InteriorShares at
518f03380. The original zero branch remains available in quota_tickets.
For the narrower consumer choose B = quota even at zero weight. This
is sufficient and all weights in the tested grid are positive.

```lean
theorem grant_tickets (a : Fin 3 → ℕ → ℕ × ℕ → ℕ)
    (data : ∀ (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val+1),
      ∃ rate : ℕ,
        let q := i.val+1
        let S := fromTickets k q lo i.isLt (menuAt q rate)
        let C := cases selected k q
        let key := bandKey k q
        ∀ g ∈ C.image key,
          (∑ c ∈ C.filter (fun c => key c = g),
            ∑ x ∈ S.family.toPaths.members selected c,
              avg (fun a => avg (S.family.toPaths.mass x a))) ≤
            handoff * ((grant (C.image key) (quota k q) (a k q) g : ℚ) / denom k q)) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2
```

Apply quota_tickets. At each k,i,lo choose rate from data and use
grant on the actual image with the stated arguments. The member field
is the hypothesis by reduction and the second field is Or.inr of
grant_sum. No per-case price and no weighted cap remain.

A compact proposal uses row number 3(q−4)+k.val and per-group tag
32·previous+endpoint. Each endpoint is at most 28. The previous
endpoint is at most 12 because every nonfinal endpoint belongs to
a menu. Thus nine low bits suffice for tag. Store a share in the
next 21 bits and the concatenated row offsets in ten-bit fields.
A missing tag returns zero. This lookup only proposes a, so a
misdecoded value still has to pass the member bill. The data must
never determine which groups are checked.
