import Uniform2754IncompleteWaveSoloRun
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
variable {k : Fin 3} {B : ℕ}

def remainingLabel (i : Itinerary n) (B : ℕ) (j : Fin n) :=
  (B = 28 ∧ j ∈ i.first.z.names) ∨ j ∈ i.last.z.names ∨
  (B = 28 ∧ j ∈ i.first.touched ∧ (j ∈ i.last.touched ∨ j ∈ i.endSet)) ∨
  (j ∈ i.last.touched ∧ j ∈ i.endSet)

def RemainingBound (k : Fin 3) (n B : ℕ) :=
  ∀ (i : Itinerary n) (bs : List Bool) (w : Shape n) (j : Fin n), j ∈ i.own →
    i.remainingLabel B j → MassBound (i.Observed k B bs w j) (i.point B w j)

theorem rolesOfRemaining (stop : B ≤ 32) (rem : RemainingBound k n B) :
    RoleBound k n B := by
  intro i bs w j own D obs
  by_cases rest : i.remainingLabel B j
  · exact rem i bs w j own rest D obs
  rcases D.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · rw [empty,sum_empty]
    exact i.pointNN ..
  obtain ⟨_,⟨r,b,_,m,_⟩,_⟩ := obs v hv
  have mem := own
  rw [ownership m,mem_union,mem_union] at mem
  unfold remainingLabel at rest
  by_cases first : B = 28 ∧ j ∈ i.first.touched
  · obtain ⟨rfl,hit⟩ := first
    have no : ¬(j ∈ i.last.touched ∨ j ∈ i.endSet) :=
      fun h => rest (.inr (.inr (.inl ⟨rfl,hit,h⟩)))
    have used := (mem_union.mp hit).resolve_right (fun z => rest (.inl ⟨rfl,z⟩))
    exact firstSolo m own used (fun h => no (.inl h)) (fun h => no (.inr h)) D obs
  have free : B = 28 → j ∉ i.first.touched := fun h z => first ⟨h,z⟩
  have next : j ∈ i.last.touched ∨ j ∈ i.endSet := by
    apply mem.resolve_left
    split
    next h => exact free h
    simp
  by_cases last : j ∈ i.last.touched
  · have used := (mem_union.mp last).resolve_right (fun z => rest (.inr (.inl z)))
    have off : j ∉ i.endSet := fun e => rest (.inr (.inr (.inr ⟨last,e⟩)))
    exact lastSolo m own used free off D obs
  exact terminalSolo stop own (next.resolve_left last) free last D obs

theorem bridgeOfRemaining (stop : B ≤ 32) (rem : RemainingBound k n B) :
    BridgeBound k n B :=
  bridgeOfSingle stop (singleOfRoles (rolesOfRemaining stop rem))

#print axioms bridgeOfRemaining
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
