import Uniform2754IncompletePrefixAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem

def offset (x n y : ℕ) := (y+2049-(x*2^n)%2049)%2049

def wraps (x n y : ℕ) :=
  2^n / 2049 + if offset x n y < 2^n % 2049 then 1 else 0

theorem residues (x n y : ℕ) : (Reentry.fiber x n y).card ≤ wraps x n y := by
  have rem (b : Bits n) (hb : b ∈ Reentry.fiber x n y) :
      Reentry.encode n b % 2049 = offset x n y := by
    have e := (mem_filter.mp hb).2
    unfold Reentry.endpoint at e
    unfold offset
    omega
  rw [←card_range (wraps x n y)]
  refine card_le_card_of_injOn (fun b => Reentry.encode n b / 2049) ?_ ?_
  · intro b hb
    have h := rem b hb
    have lt := Reentry.small n b
    apply mem_range.mpr
    dsimp only
    unfold wraps
    split <;> omega
  intro b hb c hc eq
  have h := rem b hb
  have i := rem c hc
  apply Reentry.faithful n
  dsimp only at eq
  omega

#print axioms residues
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
