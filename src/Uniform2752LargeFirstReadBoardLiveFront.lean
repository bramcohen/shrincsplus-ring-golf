import Uniform2752LargeFirstReadBoardClip

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Large Contacts.Sieve.Small
open Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandSieveUpperRef (upperRef SCALE)
namespace Board
variable {h r : ℕ} {F N : Type} [DecidableEq F] [DecidableEq N] [Fintype F] [Fintype N]
    {t : Timeline} {c : Change}
variable (w : Path) (j : ℕ) (L : Finset (List Arc)) (z : ℕ)
local notation "P" => firstPlan 29 r
local notation "U" => bundles P L z
local notation "X" => Board t c (Markers U) F N h
local notation "A" => liveLists P w j L z

theorem live_front (b : Bool) (hz : z < 7) (en : ∀ xs ∈ L, Enumerated xs)
    (branch : ∀ xs ∈ L, xs ∈ triples ↔ b = true)
    (loc : X → Interval) (marks : ∀ a, loc (mark a) = marked w j a)
    (guard : X → Bool) (dest : ∀ a, (loc a).continued = false → Reads.target w (loc a) (guard a))
    (p : X → ℚ) (H : ℚ) (nn : ∀ x, 0 ≤ p x)
    (cap : ∀ a : Markers U, firstLive P 1 j w a.choice.val →
      p (mark a) ≤ ((r-earlier w j a : ℕ) : ℚ) / 2048)
    (front : ((upperRef 29 r (5-j) b Q29.K).getD z 0 : ℚ) / SCALE ≤ H) :
    Donor.namedHeads U (firstSites U) (firstWeight P 1 j w 1) p (excess loc) H
      (fun a => headRate (loc a) (rootRate b j (guard a) (loc a).start)) := by
  refine clip_heads w j p _ _ _ (joint_front w j L z b hz en branch loc marks guard dest
    (clipped w j p) H (clipped_nn w j p nn) ?_ front)
  intro a
  change (if firstLive P 1 j w a.choice.val then p (mark a) else 0) ≤ _
  split
  · exact cap a (by assumption)
  positivity

#print axioms live_front
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
