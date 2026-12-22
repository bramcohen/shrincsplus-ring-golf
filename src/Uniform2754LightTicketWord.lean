import Uniform2754LightSideBank
import Uniform2754ChainRadiusProofJointShiftLightDueWords

/-! UNTESTED. Check the mass and the packed value separately.
Choosing mass+1 works even when the fixed radix would overflow. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open _root_.Uniform2754.Small.Packed (limb)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
namespace FeeArrays

structure TicketWord where
  base : ℕ
  value : ℕ

namespace TicketWord

def atSize (z : TicketWord) (n s j : ℕ) :=
  let i := s*(n+1)+j
  let width := z.base.log2
  if z.base = 2^width then (z.value >>> (width*i)) % z.base
  else limb z.base z.value i

theorem atSize_eq (z : TicketWord) (n s j : ℕ) :
    z.atSize n s j = limb z.base z.value (s*(n+1)+j) := by
  simp only [atSize]
  split
  · rename_i h
    have power : 2^(z.base.log2*(s*(n+1)+j)) = z.base^(s*(n+1)+j) := by
      rw [pow_mul, ← h]
    rw [Nat.shiftRight_eq_div_pow, power]
    rfl
  · rfl

def Valid (z : TicketWord) (w : BatchMenu.Stream) (n : ℕ) : Prop :=
  w n 1 < z.base ∧ w n z.base = z.value

def compute (w : BatchMenu.Stream) (n : ℕ) : TicketWord :=
  let B := w n 1 + 1
  ⟨B, w n B⟩

theorem compute_valid (w : BatchMenu.Stream) (n : ℕ) :
    (compute w n).Valid w n := ⟨Nat.lt_succ_self _, rfl⟩

theorem Valid.read {z : TicketWord} {w : BatchMenu.Stream} {x : Tickets} {n : ℕ}
    (ok : z.Valid w n) (rep : BatchMenu.Rep n x w) (s j : ℕ) (hs : s ≤ n) (hj : j ≤ n) :
    z.atSize n s j = x n s j := by
  rw [atSize_eq, ← ok.2]
  exact BatchMenu.read rep _ n s j le_rfl hs hj ok.1

/-- The fee table needs the small side only up to size twelve. -/
abbrev Rows := Bool → ℕ → TicketWord

def decode (Z : Rows) (s : ℕ) : Side :=
  fun big n j => (Z big n).atSize n s j

theorem covers (Z : Rows) (s q : ℕ) (w : Bool → ℕ → BatchMenu.Stream) (x : Bool → Tickets)
    (rep : ∀ big n, BatchMenu.Rep n (x big) (w big n))
    (ok : ∀ big n, s ≤ n → n ≤ q → (big = false → n ≤ 12) →
      (Z big n).Valid (w big n) n) :
    FeeArrays.Covers (decode Z s) (fun big n j => x big n s j) s q := by
  intro big n j low high hj small
  exact (ok big n low high small).read (rep big n) s j low hj

#print axioms covers
end TicketWord
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
