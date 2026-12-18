import Uniform2754HighLoadCarrierSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

/-! ### Role-pinned site pools matching the generator

This file refines the live site pool of `Uniform2754HighLoadCarrierTapePaid.lean`
(`sitePool B s t h = {x | live (play x) (goal B t) s = h}`) into the pools that match the
carrier generator, where every seed is a role start `(Coins.start B a v, a)` for a fixed role
`v`.  Such a seed deterministically threads the site `siteAt v.offset` at its own first-contact
date `B + v.lag` (`Coins.right`).

Two pools are built on top of `sitePool`'s `live` condition:

* `sitePoolRole B s t v` — the live seeds that additionally visit `siteAt v.offset` at date
  `B + v.lag`.  Since every member shares that site, the free-source union bound
  (`Coins.freeSource`) applies *at that date* and the suffix pin (`Reentry.Partial.pin`) carries
  it forward to the offered start `s`.  This is the **ordinary marker**: it credits from
  `B + lag`, giving price `2^46 * Reentry.Partial.siteRate (s - (B + lag))`.

* `sitePoolNear B s t v c` — the sub-pool whose single tape bit `c` used on the step from
  `B + lag` to `B + lag + 1` is fixed.  Fixing one more bit pins the site one date later, at
  `B + lag + 1` (`step (siteAt v.offset) c`), so the **near marker** credits from
  `B + lag + 1`, giving price `2^46 * Reentry.Partial.siteRate (s - (B + lag + 1))`.

**Fallback option (A).**  If the near marker cannot be credited from `B + lag + 1` — i.e. when
the side condition `B + lag + 1 ≤ s` fails — it may instead be pinned at `B + lag` via
`sitePoolRole_pinSparse`, at the cost of one fewer step of credit: its price rises by the
factor `siteRate (s - (B + lag)) / siteRate (s - (B + lag + 1)) ≈ 2`.  This records option (A):
pin the near marker at `B + lag`, at a factor-2 cost to its credit. -/

namespace Coins.Account.CarrierTapePaid
variable {n : ℕ}

/-! ### The ordinary (role) marker pool -/

/-- The live seeds that additionally visit `siteAt v.offset` at the role's first-contact date
`B + v.lag`. -/
def sitePoolRole (B s : ℕ) (t : Tape) (v : Role) : Finset Seed :=
  univ.filter (fun x => Coins.Account.live (play x) (goal B t) s = true ∧
    (play x).site (B + v.lag) = siteAt v.offset)

theorem mem_sitePoolRole {B s : ℕ} {t : Tape} {v : Role} {x : Seed} :
    x ∈ sitePoolRole B s t v ↔
      Coins.Account.live (play x) (goal B t) s = true ∧
        (play x).site (B + v.lag) = siteAt v.offset := by
  rw [sitePoolRole, mem_filter]
  exact and_iff_right (mem_univ _)

/-- **Ordinary marker, pinned from `B + lag`.**  Every seed of `sitePoolRole` shares the site
`siteAt v.offset` at date `B + v.lag`, so `freeSource` gives the sparse certificate there, and
the suffix `pin` carries it to the offered start `s` at price `2^46 * Reentry.Partial.siteRate (s - (B + lag))`. -/
theorem sitePoolRole_pinSparse (B s : ℕ) (t : Tape) (v : Role)
    (h : B + v.lag ≤ s) (hs : s ≤ 44) :
    Sparse play blank (sitePoolRole B s t v) s (2^46 * Reentry.Partial.siteRate (s - (B + v.lag))) := by
  have hd : B + v.lag ≤ 44 := le_trans h hs
  have free : Sparse play blank (sitePoolRole B s t v) (B + v.lag) (2^46) := by
    refine Coins.freeSource hd ?_
    intro x hx y hy
    rw [(mem_sitePoolRole.mp hx).2, (mem_sitePoolRole.mp hy).2]
  exact Reentry.Partial.pin free (Subset.refl _) h hs
    (fun x hx => (mem_sitePoolRole.mp hx).2)
    (fun x hx => (live_iff (play x) (goal B t) s).mp (mem_sitePoolRole.mp hx).1)

/-! ### The near marker pool -/

/-- The sub-pool of `sitePoolRole` whose tape bit `c` used on the step from date `B + v.lag`
to `B + v.lag + 1` is fixed. -/
def sitePoolNear (B s : ℕ) (t : Tape) (v : Role) (c : Bool) : Finset Seed :=
  (sitePoolRole B s t v).filter (fun x => (play x).dir (B + v.lag) = c)

theorem mem_sitePoolNear {B s : ℕ} {t : Tape} {v : Role} {c : Bool} {x : Seed} :
    x ∈ sitePoolNear B s t v c ↔
      x ∈ sitePoolRole B s t v ∧ (play x).dir (B + v.lag) = c := by
  rw [sitePoolNear, mem_filter]

/-- **The near marker shares a site one date later.**  Fixing the bit `c` on top of the role's
site at `B + v.lag` pins the site at `B + v.lag + 1` to `step (siteAt v.offset) c`. -/
theorem sitePoolNear_site {B s : ℕ} {t : Tape} {v : Role} {c : Bool} {x : Seed}
    (hx : x ∈ sitePoolNear B s t v c) :
    (play x).site (B + v.lag + 1) = step (siteAt v.offset) c := by
  obtain ⟨hr, hc⟩ := mem_sitePoolNear.mp hx
  rw [(play x).follows (B + v.lag), (mem_sitePoolRole.mp hr).2, hc]

/-- **Near marker, pinned from `B + lag + 1`.**  Every seed of `sitePoolNear` shares the site
`step (siteAt v.offset) c` at date `B + v.lag + 1`, so `freeSource` gives the sparse certificate
there, and `pin` carries it to the offered start `s` at price
`2^46 * Reentry.Partial.siteRate (s - (B + lag + 1))`. -/
theorem sitePoolNear_pinSparse (B s : ℕ) (t : Tape) (v : Role) (c : Bool)
    (h : B + v.lag + 1 ≤ s) (hs : s ≤ 44) :
    Sparse play blank (sitePoolNear B s t v c) s (2^46 * Reentry.Partial.siteRate (s - (B + v.lag + 1))) := by
  have hd : B + v.lag + 1 ≤ 44 := le_trans h hs
  have free : Sparse play blank (sitePoolNear B s t v c) (B + v.lag + 1) (2^46) := by
    refine Coins.freeSource hd ?_
    intro x hx y hy
    rw [sitePoolNear_site hx, sitePoolNear_site hy]
  exact Reentry.Partial.pin free (Subset.refl _) h hs
    (fun x hx => sitePoolNear_site hx)
    (fun x hx => (live_iff (play x) (goal B t) s).mp
      (mem_sitePoolRole.mp (mem_sitePoolNear.mp hx).1).1)

/-! ### Membership of the generator's role starts -/

/-- A role start `(Coins.start B a v, a)` visits `siteAt v.offset` at its first-contact date
`B + v.lag` (`Coins.right`), satisfying the role conjunct unconditionally. -/
theorem start_mem_role (B : ℕ) (a : Tape) (v : Role) :
    (play (start B a v, a)).site (B + v.lag) = siteAt v.offset :=
  Coins.right a (B + v.lag) (siteAt v.offset)

/-- A live role start `(Coins.start B a v, a)` lies in `sitePoolNear` for `c` its own tape's bit
at the step from `B + v.lag`. -/
theorem start_mem_near (B s : ℕ) (t a : Tape) (v : Role)
    (hlive : Coins.Account.live (play (start B a v, a)) (goal B t) s = true) :
    (start B a v, a) ∈ sitePoolNear B s t v ((play (start B a v, a)).dir (B + v.lag)) :=
  mem_sitePoolNear.mpr ⟨mem_sitePoolRole.mpr ⟨hlive, start_mem_role B a v⟩, rfl⟩

#print axioms sitePoolRole_pinSparse
#print axioms sitePoolNear_pinSparse
#print axioms start_mem_near

end Coins.Account.CarrierTapePaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
