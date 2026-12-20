import Uniform2754HighSourceOrderedEventOrdSourceOriented

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem target_average (k : Fin 3) {j n : ℕ} (hi : j+1+n ≤ 46)
    (f : Bits n → ℚ) : avg (fun r => f (targetBits k r j n)) = avg f := by
  let swap : Ticket × Bits n → Ticket × Bits n :=
    fun t => (Wide.replace t.1 (j+1) t.2, read (Event.path k t.1) (j+1) n)
  have inj : Function.Injective swap := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    change (Wide.replace x (j+1) b, read (Event.path k x) (j+1) n) =
      (Wide.replace y (j+1) c, read (Event.path k y) (j+1) n) at h
    obtain ⟨e,w⟩ := Prod.mk.inj h
    have bc : b = c := by
      have hb := Wide.extract k x (j+1) b hi
      rw [e,Wide.extract k y (j+1) c hi] at hb
      exact hb.symm
    subst c
    exact Prod.ext (Wide.replaceInj k x y (j+1) b hi e w) rfl
  let e := Equiv.ofBijective swap ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  let F := fun p : Ticket × Bits n => f (turnPerm (firstFrame k p.1 j) n p.2)
  have he := avgCongr e.symm F
  have eq : (fun p => F (e.symm.symm p)) =
      fun p : Ticket × Bits n => f (targetBits k p.1 j n) := by
    funext p
    change f (turnPerm (firstFrame k (Wide.replace p.1 (j+1) p.2) j) n
      (read (Event.path k p.1) (j+1) n)) = _
    rw [replace_turn k _ (show j < 46 by omega)]
    rfl
  rw [eq,avgProd,avgProd (fun p : Ticket × Bits n => f (targetBits k p.1 j n))] at he
  simp only [avgConst] at he
  have ht (r : Ticket) : avg (fun b : Bits n => F (r,b)) = avg f :=
    (avgCongr (turnPerm (firstFrame k r j) n).symm f).symm
  simpa only [ht,avgConst] using he.symm

#print axioms target_average
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
