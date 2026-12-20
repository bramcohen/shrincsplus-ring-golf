import Uniform2754IncompleteWaveRepairSolo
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

def paired (i : Itinerary n) (B : ℕ) (j : Fin n) :=
  (B = 28 ∧ j ∈ i.first.touched ∧ (j ∈ i.last.touched ∨ j ∈ i.endSet)) ∨
  (j ∈ i.last.touched ∧ j ∈ i.endSet)

def PairedBound (k : Fin 3) (n B : ℕ) :=
  ∀ (i : Itinerary n) (bs : List Bool) (w : Shape n) (j : Fin n), j ∈ i.own →
    i.paired B j → MassBound (i.Observed k B bs w j) (i.point B w j)

theorem remainingOfPaired (pay : PairedBound k n B) : RemainingBound k n B := by
  intro i bs w j own rest
  by_cases both : i.paired B j
  · exact pay i bs w j own both
  intro D obs
  rcases D.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · rw [empty,sum_empty]
    exact i.pointNN ..
  obtain ⟨_,⟨r,b,_,m,_⟩,_⟩ := obs v hv
  rcases rest with ⟨rfl,z⟩ | z | hit
  · have no : ¬(j ∈ i.last.touched ∨ j ∈ i.endSet) :=
      fun h => both (.inl ⟨rfl,mem_union_right _ z,h⟩)
    exact firstRepairSolo m own z (fun h => no (.inl h)) (fun h => no (.inr h)) D obs
  · have last : j ∈ i.last.touched := mem_union_right _ z
    have free : B = 28 → j ∉ i.first.touched :=
      fun eq h => both (.inl ⟨eq,h,.inl last⟩)
    exact lastRepairSolo m own z free (fun e => both (.inr ⟨last,e⟩)) D obs
  exact (both hit).elim

theorem bridgeOfPaired (stop : B ≤ 32) (pay : PairedBound k n B) :
    BridgeBound k n B :=
  bridgeOfRemaining stop (remainingOfPaired pay)

#print axioms bridgeOfPaired
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
