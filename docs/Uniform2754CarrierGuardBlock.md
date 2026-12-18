# Is the guard-contact fallback a block of the carrier BlockFold?

This is read-only research: no Lean was written and nothing was committed or sent. Paths use
T = `uniform2754/hybrid-work/leader/record2756/trade2755/`. "wt" means the d1start working tree
(branch uniform2754-d1high, including uncommitted edits). "sg" means origin/main.
The numeric check is in `scratchpad/guardblk_check.py`, with its data in `scratchpad/guardblk_data/`.

## Verdict (one paragraph)

**No. It does not fit as a block of the carrier instance.** It does fit, exactly, an existing
Lean shape on the endpoint side: `Link.reviewProjected` at j = 25.

The carrier fold `foldVal (carrierK L) (datesFrom s).reverse Seed` (wt T/Uniform2754CarrierBlockFold.lean:42-43, 206-207) works over `Census = ⟨centers,a,b,c,d⟩`
(wt T/Uniform2754HighSourceRolling.lean:9-15). It is sound only because its seed pays the terminal
tariff: `pay : table8 k h ≤ h! * Seed (terminal k h)` (CarrierBlockFold.lean:358;
CarrierPaid.lean:77-83, 98).

The fallback `p = A[0,:,:q+1,0]*(2q/2048)` (sg T/Uniform2754ChainRepairPhysicalBulk.py:124-125) is
the one charge that uses no census. It never reads `V` (Bulk.py:126-129 is the separate census
branch), and it keeps only the r = 0 column (no marked mass). In the vector picture it replaces
`V[b]` by the census-free vector `(2q/2048)·e_0`. That vector does not pay `table8` on non-empty
terminals. At j = 25 the only PinDates starts are s = 28, 32 and 36. Bulk.py prices s = 28 and
s = 32 at nothing (`d<10`, Bulk.py:116). At s = 36 the fold is empty and Top = Seed, which is the
census source z36, and z36 ≥ 342·zG on every one of the 129 cells (GuardStarts.csv). So no
`Rolling.roll` fold from a `pay`-valid seed can reach `guardPrice`.

The `2q/2048` is also not a thinning weight. `release e w n = C(departures,n)·(1/256|1/512)^n`
(wt T/Uniform2754HighSourceRollingBlock.lean:39-40) equals 1 on a degenerate block with
n = j+l-returns = 0. A one-block `Rolling.Step` would therefore carry `2q/2048` only as hand-set
`rank·marker` data (`localFee`, :42-43; `lane`/`roll`,
wt T/Uniform2754HighSourceRollingRecurrence.lean:7-9, 41-43; `reuse 0 0 0 0 0 = 1`,
RollingPools.lean:10-14). That data would then have to pass `Colors.accepts` against the physical
strips (wt T/Uniform2754ChainRepairPhysicalSupply.lean:24-28) while still paying `table8`. The
factor is really a union bound over where the one kept guard contact sits: 2q sites out of
`2^min(11,45-j)` = 2048 at j = 25.

The right home is the projected-endpoint route:

    guardPrice u q  ≈  Link.reviewProjected 1 (mom[u,q,26]) q 25 11

(sg T/Uniform2754HighEndpointLink.lean:108-114, with `genCount` = `markCoeff`). The match is exact
up to float rounding: a relative difference of at most 5.6e-16 on all 129 cells, with the exact
value above `guardPrice` in 68 of them. So the replacement is an s-free `ProjectedSound`-type
statement at j = 25, plus a `decide +kernel` arithmetic check. It is not a `fold_bound_via`
instance.

## Point by point

1. **Fixed state.** It does not fit the carrier `Census` in any useful way. The only Census
   reading is "a point mass `2q/2048` on the empty census `terminal 0 0 = ⟨0,0,0,0,0⟩`
   (HighSourceRolling.lean:19), read at marker age 0". That seed violates `pay` for every (k,h)
   with `table8 k h > 0`, so `paidFold`/`paidMixOfReach` (CarrierBlockFold.lean:351-388) do not
   apply. The marker age is also off: the fallback uses `A[0]`, while the s = 36 census branch uses
   `A[idx]` with `idx = min(10, t+21-b) = 10` (Bulk.py:127). The (k,h,f) Window
   (sg uniform2754/BLOCK_STATE.md:12-22, 132-158) carries companions between blocks, and the
   fallback has none: it drops everything except the final guard contact.
2. **Entry vector.** It is neither `startSet H` through `census` (`EntryMixVia`,
   CarrierBlockFold.lean:299-309) nor the Binomial `rootMix` (BLOCK_STATE.md:51). It is a mixture
   over marked-role pairs (c,k), with c the alias count ≤ 2 and k the fresh degree ≤ q, restricted
   to `min 11 (c+k) = 11`. The weights are `markCoeff c k · mom[u,q,26][k] · g(u,26)^k ·
   markDouble c k / 1024^c` (Bulk.py:121, 131, 139). I checked that `g(u,26) = 1` for
   u = 16, 32, 64.
3. **Kernel.** If you insist on the generic library (sg/912c9a25
   `Uniform2754BlockFoldGeneric.lean`), you get a degenerate one-block instance: S = Fin 3 × Fin 78,
   kernel = scaling by `2q/2^min(11,45-j)`, Seed = 1, and the terminal value is the constant
   `2q/2048`. Then `EntryMix … (foldVal K [b] 1)` equals `reviewProjected` by unfolding, and
   `fold_bound` (:131-134) is `le_rfl`. This is a wrapper with no physical content: the soundness
   sits entirely in the step "physical cost ≤ this sum", which no `Rolling.Step` supplies.
4. **Equality or bound.** The exact rational
   `reviewProjected 1 M q 25 11 = guardPrice u q · (1 + ε)`, with |ε| ≤ 5.6e-16. It is above in
   68 cells and below in 61, because `guardPrice` is the decimal of a float sum over `mark0.txt`
   doubles, 89 of whose entries are rounded (sg T/Uniform2754HighEndpointMarkers.lean:13-18). So
   it is equal as a model but not as rationals. The physical statement is a bound: piece ≤ price.
   The arithmetic should be stated against the exact value, or with the 11/10 slack that
   `CarrierPriceSlackM` already grants.
5. **Existing Lean pieces.**
   - `Rolling.roll` with a degenerate step gives `rank·marker`, not `2q/2048`, because `release`
     at n = 0 is 1. So the answer is no: the factor would be asserted, not derived.
   - `A[0,c,k,0]` maps to **`Uniform2754.EndMarker.markCoeff c k`** (sg
     T/Uniform2754HighEndpointMarkers.lean:33, exact integers), and to
     **`EndCoverWired.genCount`** (sg T/Uniform2754HighEndpointCoverWired.lean:37). `genCount` is
     proved equal to the `pack_complete.cpp` r = 0 DP with no hypothesis (CoverWired docstring
     :1-25, through greimela CH26 `Pack.dpAgrees_table`). `markSize`/`markClass`/`markDouble` are
     at Markers.lean:73-89. The Python formula is `HighEndpointTailCheck.py` `tail()` (sg, lines
     ~50-55), which is literally the Bulk.py fallback at general t.
   - `HighSourceRolling.terminal`, `endTariff` (CarrierPaid.lean:77) and `table8`
     (Alias29PinAllTable.lean:10) are the **census-36 terminal tariff**
     (`pack_rank_terminal.bin`, Bulk.py:55-57), so they correspond to z36, not to the fallback.
6. **The theorem that replaces `GuardContactPriceM`** (wt
   T/Uniform2754CarrierClassLink.lean:203-207, uncommitted; the committed `GuardContactPrice` is
   at GuardContact.lean:320-321):

   ```lean
   /-- Exact fallback price: the review's projected price at j = 25, size 11, target 1. -/
   def guardExact (u q : ℕ) : ℚ :=
     Forest.Physical.Link.reviewProjected 1 (guardMom u q) q 25 11
     -- guardMom u q kk = mom[u,q,26][kk] as an exact rational (g(u,26) = 1)

   /-- Physical input (replaces GuardContactPriceM): ProjectedSound at j = 25, weight 1. -/
   def GuardProjectedSound : Prop :=
     ∀ g ∈ guardPrices,
       Forest.Physical.piece (widthIndex g.u) g.q 25 8 ≤
         Load.unitCap (widthIndex g.u) * guardExact g.u g.q

   /-- Arithmetic, decide +kernel over 129 cells. -/
   theorem guardExact_slack : ∀ g ∈ guardPrices, guardExact g.u g.q ≤ 11/10 * guardPrice g.u g.q

   /-- Link: `tested` by its `piece ≤ p` disjunct; no rolling start, no PinDates. -/
   theorem guard_tested (h : GuardProjectedSound) :
     ∀ g ∈ guardPrices, Forest.Physical.tested (widthIndex g.u) g.q 25 (by decide) 8
       (Load.unitCap (widthIndex g.u) * guardExact g.u g.q) := fun g hg => Or.inr (h g hg)
   ```

   Set `withGuardM`'s (25, 99) price to `cap·guardExact`. `CarrierPriceSlackM` then holds at the
   129 cells by `guardExact_slack`, since `table_guard_match` books zG there. If you keep
   `cap·guardPrice` as the price instead, use `guardExact ≤ (1 + 2^-50)·guardPrice` and absorb it
   in the 11/10 slack; the bare `≤ guardPrice` fails in 68 cells.
7. **Direct s-free aggregation (the argument `GuardProjectedSound` needs).** For a class-8
   (size ≥ 11) complete occurrence at cut 25:
   1. Discard every census and marked contact except the last guard contact. This is an upper
      bound because it drops constraints.
   2. The surviving structure is a minimal zero-gap cover with alias count c and fresh degree k.
      Its count is at most `genCount c k = markCoeff c k`, with the alias weight `1024^-c`. This
      part is proved (CoverWired).
   3. The fresh-degree weight is at most the archived moment `mom[u,q,26][k]`. This is open; it is
      the same moment obligation as the endpoint route, HighEndpointLedger.md:98-104.
   4. Union bound on the position of the final guard contact: 2q admissible sites out of
      `2^min(11,45-j)`, which is 2048 at j = 25.
   5. Collapse pairs to the size `min(11,c+k)`, and double once at ≥ 11 (`markDouble`).

   Summing gives `reviewProjected` with no s. This is `Link.ProjectedSound`
   (HighEndpointLink.lean:130-134) moved from the endpoint dates j = 26..35 (:98-104, :119-121) to
   j = 25, with `cellWeight` = 1 and target `unitCap`. `ProjectedSound` itself is still unproved
   (Link.lean:61-63), so the guard should be proved by the same lemma as the endpoint cells, made
   uniform in j ≤ 34, not by a separate carrier construction.

   The per-(c,k) minimum with census sources (Bulk.py:126-129) is not needed, because Lean books
   zG, the pure fallback (GuardContact.lean:262-264).
