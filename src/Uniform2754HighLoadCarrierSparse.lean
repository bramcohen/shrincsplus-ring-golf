import Uniform2754HighLoadCarrierTapePaid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

/-! ### Discharging the center-account `Sparse` bound for the start accounts

The one external hypothesis left by `siteAccounts`
(`Uniform2754HighLoadCarrierTapePaid.lean`) is, for every tape `t` and every hot lane,

  `Sparse play blank (sitePool B s t true) s (Mc i t)`.

Every seed `x` in `sitePool B s t true` is live against `goal B t` at the offered start `s`,
i.e. `(play x).site s = (goal B t).site s` (`live_iff`).  So all seeds in the pool share a
*fixed* site at date `s`.  That is exactly the hypothesis of the free-source counting bound
`Coins.freeSource` (`Uniform2754ChainRepairSource.lean`), which, for any family whose members
agree on their site at a date `d ≤ 44`, gives `Sparse play blank · d (2^46)`.  Hence the bound
holds **unconditionally** (for every `s ≤ 44`, every depth `B`, every tape `t`) with the
free-source price `Mc = 2^46`, with no appeal to the carrier-specific parameters.

Note this price equals the `fresh` fee (`Credit.fee fresh = 2^46`): a center account priced at
`2^46` is no cheaper than a fresh account, so this discharges the obligation but does not by
itself make the center lane economical — a tighter `Mc` would need a refinement of the pool
(e.g. the `pin`/`cluster` suffix lemmas) rather than the crude union bound. -/

namespace Coins.Account.CarrierTapePaid

/-- **The center-account `Sparse` bound, from `freeSource`.**  All seeds of the live site pool
share the site `(goal B t).site s` at the offered start `s ≤ 44`, so the free-source union
bound gives the sparse certificate at price `2^46`. -/
theorem sitePool_sparse (B : ℕ) {s : ℕ} (hs : s ≤ 44) (t : Tape) :
    Sparse play blank (sitePool B s t true) s (2^46) := by
  refine Coins.freeSource hs ?_
  intro x hx y hy
  rw [mem_sitePool] at hx hy
  rw [(live_iff (play x) (goal B t) s).mp hx, (live_iff (play y) (goal B t) s).mp hy]

/-- **The start accounts with no external `Sparse` hypothesis.**  Instantiating `siteAccounts`
at the free-source price `Mc = 2^46` discharges the sparse obligation via `sitePool_sparse`, so
the `Accounts'` bundle holds for any `B ≤ 44`, `s ≤ 44` and hot vector `H`. -/
theorem siteAccounts_free {J : Type} (n s B : ℕ) (hB : B ≤ 44) (hs : s ≤ 44)
    (H : J → Fin n → Bool) :
    Accounts' n s B (fun i t l => sitePool B s t (H i l)) H
      (fun i t l => siteAccount B s (2^46) (H i l)) :=
  siteAccounts n s B hB hs H (fun _ _ => 2^46) (fun _ t _ _ => sitePool_sparse B hs t)

#print axioms sitePool_sparse
#print axioms siteAccounts_free

end Coins.Account.CarrierTapePaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
