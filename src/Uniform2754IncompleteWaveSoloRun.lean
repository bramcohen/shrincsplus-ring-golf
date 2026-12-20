import Uniform2754IncompleteWaveSolo
import Uniform2754IncompleteWaveRunOnly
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
variable {i : Itinerary n} {k : Fin 3} {r : Ticket} {b : Bucket n} {B : ℕ}
variable {j : Fin n} {w : Shape n} {bs : List Bool}

theorem lastSolo (m : i.matched k B r b) (own : j ∈ i.own) (used : j ∈ i.last.u.owners)
    (firstFree : B = 28 → j ∉ i.first.touched) (off : j ∉ i.endSet) :
    MassBound (i.Observed k B bs w j) (i.point B w j) := by
  have f : (if B = 28 then i.first.point 28 j else 1) = 1 := by
    split
    next h => exact Leg.idle (firstFree h) _
    rfl
  have gone : j ∉ i.last.c.Z := fun h => off (mem_union_right _ h)
  rw [point,f,Leg.ordinaryPoint used gone,if_neg off,one_mul,mul_one]
  have start : B+(if j ∈ i.late then 4 else 0) ≤ 32 := by
    have d := (i.valid m).2.2
    obtain ⟨_,_,_,u⟩ := m
    rcases u with ⟨rfl,_⟩|⟨rfl,eq,_⟩
    · split <;> decide
    have early := Leg.earlyOwner used
    rw [←eq] at early
    rw [if_neg (disjoint_left.mp d early)]
  apply runOnly (by omega) (by decide : 32+4 ≤ 44) own used start
  intro s c a
  obtain ⟨_,fin⟩ := closed a
  exact fin.fin.physical

theorem firstSolo (m : i.matched k 28 r b) (own : j ∈ i.own) (used : j ∈ i.first.u.owners)
    (lastFree : j ∉ i.last.touched) (off : j ∉ i.endSet) :
    MassBound (i.Observed k 28 bs w j) (i.point 28 w j) := by
  have start := disjoint_left.mp (i.valid m).2.2 (Leg.earlyOwner used)
  have gone : j ∉ i.first.c.Z := by
    obtain ⟨a,x,y,u⟩ := m
    rcases u with ⟨_,_,links,fin⟩|⟨h,_⟩
    · have c : i.Closed k r b a := ⟨fin,x,y⟩
      rw [←links.late]
      intro lateMem
      have mem : j ∈ i.last.early ∪ i.last.late := mem_union_right _ lateMem
      rw [fin.total,←c.endEq] at mem
      exact (mem_union.mp mem).elim lastFree off
    omega
  rw [point,if_pos rfl,Leg.ordinaryPoint used gone,Leg.idle lastFree,if_neg off,mul_one,mul_one]
  apply runOnly (by decide) (by decide : 28+4 ≤ 44) own used (by rw [if_neg start])
  intro s c a
  obtain ⟨_,_,_,u⟩ := a
  exact u.elim (fun g => g.2.1) (fun g => by have := g.1; omega)

#print axioms lastSolo
#print axioms firstSolo
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
