import Uniform2754IncompleteWavePadCover
import Uniform2754IncompleteWaveReframe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
namespace Itinerary
variable {k : Fin 3} {B : ℕ} {i : Itinerary n} {bs : List Bool} {w : Shape n} {j : Fin n}

def Observed (i : Itinerary n) (k : Fin 3) (B : ℕ) (bs : List Bool) (w : Shape n)
    (j : Fin n) (a : Role) := ∃ e, i.extendsEnd k B bs e w ∧ e.2 j = a

theorem terminalOnly (stop : B ≤ 32) (own : j ∈ i.own) (term : j ∈ i.endSet) :
    MassBound (i.Observed k B bs w j) (roleMass (w.2 j)) := by
  let d := if j ∈ i.late then 4 else 0
  have le : d ≤ 4 := by unfold d; split <;> omega
  let y := reframe B 36 (bs ++ w.1.drop 8) (w.2 j)
  change MassBound _ (roleMass y)
  intro D h
  apply paddingLe (k:=k) (B:=B) (d:=d) (m:=y.lag-d)
  intro a ha
  obtain ⟨e,z,rfl⟩ := h a ha
  have target := (extTarget stop z).1
  obtain ⟨r,b,u,_,c,eq,_,rfl⟩ := z
  have seen : contact k 36 r (b j) (w.2 j) := by
    rw [←eq]
    exact c.fin.ending.contacts j (c.endEq ▸ term)
  have last := seen.1.1
  have lag : y.lag = 36-B+(w.2 j).lag := rfl
  refine ⟨by omega,r,b j,?_,?_⟩
  · simp only [snapshot,if_pos own,d]
  rw [show d+(y.lag-d) = 36-B+(w.2 j).lag by omega]
  exact reframeEq (by omega : B ≤ 36) target.symm ⟨seen.1.2.1,seen.2⟩

#print axioms terminalOnly
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
