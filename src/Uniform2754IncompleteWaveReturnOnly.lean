import Uniform2754IncompleteWavePaired
import Uniform2754IncompleteWaveLastSurvivor
import Uniform2754IncompleteWaveSkip
import Uniform2754IncompleteWaveFirstSurvivor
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
variable {k : Fin 3} {B : ℕ} {i : Itinerary n} {j : Fin n} {r : Ticket} {b : Bucket n}

def ReturnBound (k : Fin 3) (n B : ℕ) :=
  ∀ (i : Itinerary n) (bs : List Bool) (w : Shape n) (j : Fin n), j ∈ i.own →
    j ∈ i.first.touched → j ∈ i.first.c.Z →
    MassBound (i.Observed k B bs w j) (i.point B w j)

theorem return32 (pay : ReturnBound k n 32) : RoleBound k n 32 := by
  refine rolesOfRemaining (by decide) (remainingOfPaired ?_)
  intro i bs w j own pair D obs
  rcases D.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · rw [empty,sum_empty]
    exact i.pointNN ..
  obtain ⟨_,⟨r,b,_,m,_⟩,_⟩ := obs v hv
  rcases pair with ⟨bad,_⟩|⟨used,last⟩
  · omega
  rcases mem_union.mp last with live|late
  · exact lastSurvivor m own live (by intro; omega) D obs
  obtain ⟨_,_,_,u⟩ := m
  rcases u with ⟨bad,_⟩|⟨_,eq,_⟩
  · omega
  exact pay i bs w j own (by rw [eq]; exact used) (by rw [eq]; exact late) D obs

theorem nextClass (m : i.matched k 28 r b) (used : j ∈ i.first.touched)
    (later : j ∈ i.last.touched ∨ j ∈ i.endSet) :
    j ∈ i.first.c.I ∨ j ∈ i.first.c.Z := by
  obtain ⟨a,x,y,h⟩ := m
  rcases h with ⟨_,_,link,fin⟩|⟨bad,_⟩
  · have c : i.Closed k r b a := ⟨fin,x,y⟩
    have mem : j ∈ i.last.early ∪ i.last.late := by
      rw [fin.total,←c.endEq]
      exact mem_union.mpr later
    rw [Leg.early,link.centers,link.fresh,link.late] at mem
    have first : j ∈ i.first.c.O ∪ i.first.c.W := by
      rw [i.first.owners,i.first.repairs]
      exact used
    have no := disjoint_left.mp i.first.c.fresh first
    simp only [mem_union] at mem
    tauto
  omega

theorem return28 (tail : RoleBound k n 32) (pay : ReturnBound k n 28) : RoleBound k n 28 := by
  refine rolesOfRemaining (by decide) (remainingOfPaired ?_)
  intro i bs w j own pair D obs
  rcases D.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · rw [empty,sum_empty]
    exact i.pointNN ..
  obtain ⟨_,⟨r,b,_,m,_⟩,_⟩ := obs v hv
  by_cases first : j ∈ i.first.touched
  · have later : j ∈ i.last.touched ∨ j ∈ i.endSet :=
      pair.elim (fun p => p.2.2) (fun p => .inl p.1)
    rcases nextClass m first later with live|late
    · exact firstSurvivor tail m own live D obs
    exact pay i bs w j own first late D obs
  exact skipFirst tail m own first D obs

theorem bridgeOfReturns (branch : B = 28 ∨ B = 32) (endPay : ReturnBound k n 32)
    (startPay : B = 28 → ReturnBound k n 28) : BridgeBound k n B := by
  refine bridgeOfSingle (by omega) (singleOfRoles ?_)
  rcases branch with rfl|rfl
  · exact return28 (return32 endPay) (startPay rfl)
  exact return32 endPay

#print axioms bridgeOfReturns
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
