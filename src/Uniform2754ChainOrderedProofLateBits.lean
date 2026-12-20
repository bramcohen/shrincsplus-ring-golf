import Uniform2754HighSourceFibre
import Uniform2754ChainOrderedProofMarker

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

/-- Swap a window of the target with a fresh uniform bit string. -/
theorem target_average (k : Fin 3) {a d : ℕ} (hi : a+d ≤ 46) (f : Bits d → ℚ) :
    avg (fun r => f (read (Event.path k r) a d)) = avg f := by
  let swap : Ticket × Bits d → Ticket × Bits d :=
    fun t => (Wide.replace t.1 a t.2, read (Event.path k t.1) a d)
  have inj : Function.Injective swap := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    change (Wide.replace x a b, read (Event.path k x) a d) =
      (Wide.replace y a c, read (Event.path k y) a d) at h
    obtain ⟨e,w⟩ := Prod.mk.inj h
    have bc : b = c := by
      have hb := Wide.extract k x a b hi
      rw [e,Wide.extract k y a c hi] at hb
      exact hb.symm
    subst c
    exact Prod.ext (Wide.replaceInj k x y a b hi e w) rfl
  let e := Equiv.ofBijective swap ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  have he := avgCongr e.symm (fun p : Ticket × Bits d => f p.2)
  change avg (fun p : Ticket × Bits d => f p.2) =
    avg (fun p : Ticket × Bits d => f (read (Event.path k p.1) a d)) at he
  rw [avgProd,avgProd (fun p : Ticket × Bits d => f (read (Event.path k p.1) a d))] at he
  simp only [avgConst] at he
  exact he.symm

#print axioms target_average
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
