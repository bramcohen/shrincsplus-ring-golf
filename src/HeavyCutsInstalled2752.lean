import HeavyCutsWidth16
import HeavyCutsWidth32
import HeavyCutsWidth64

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LargePort
set_option autoImplicit false

namespace RouteDigits

theorem installed_checks :
    ∀ k : Fin 3, ∀ u : Fin 17, ∃ cut : ℕ, ∀ t : Fin 8,
      pairedTicks Packed.bare k (u.val+29) ⟨t.val+36,by omega⟩ cut ≤
        dateCap k (u.val+29) (t.val+36) := by
  intro k u
  refine ⟨HeavyCuts2752.cutAt k u, ?_⟩
  change ∀ t : Fin 8, HeavyCuts2752.cell k u t
  fin_cases k
  · exact HeavyCuts2752.width16 u
  · exact HeavyCuts2752.width32 u
  · exact HeavyCuts2752.width64 u

theorem final_installed :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      ∀ j ∈ Ico 36 44, W k (i+1) * prob (i+1) (deepAt j k (i+1)) ≤ dateCap k (i+1) j :=
  final_of_paired Packed.bare Packed.valid_bare installed_checks

#print axioms installed_checks
#print axioms final_installed
end RouteDigits
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
