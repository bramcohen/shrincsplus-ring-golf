import Uniform2754IncompletePrefixAutomatic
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

open OrbitLimits
namespace Stem.Source
variable (d : Source q)

def forget : Source q := {d with prior := fun _ _ => True}

theorem rateLe (i : Fin q) (z : Spot) :
    d.rate k j L i z ≤ d.forget.rate k j L i z := by
  by_cases own : i ∈ Uniform2754.HighSource.names d.marks
  · have right : i ∈ Uniform2754.HighSource.names d.forget.marks := own
    rw [rate,if_pos own]
    by_cases h : ∃ x, d.hit k j L i z x
    · have first := h.choose_spec
      have lift : ∀ x, d.hit k j L i z x → d.forget.hit k j L i z x :=
        fun _ e => ⟨⟨trivial,e.1.2⟩,e.2⟩
      have h' : ∃ x, d.forget.hit k j L i z x := ⟨_,lift _ first⟩
      have second := h'.choose_spec
      have start := pinned (j:=j) (k:=k) (A:=d.forget.prior) (r:=d.sample) own
        (lift _ first).1 second.1
      have finish := FrameOf.siteUnique (show d.frame.atSite z.1 _ _ from first.2.2.2)
        second.2.2.2
      rw [dif_pos h,rate,if_pos right,dif_pos h']
      dsimp only
      rw [start,finish]
      exact le_rfl
    rw [dif_neg h]
    exact d.forget.rateNN i z
  have right : i ∉ Uniform2754.HighSource.names d.forget.marks := own
  rw [rate,if_neg own,rate,if_neg right]

#print axioms rateLe
end Stem.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
