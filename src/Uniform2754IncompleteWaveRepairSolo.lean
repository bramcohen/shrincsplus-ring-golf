import Uniform2754IncompleteWaveRepairOnly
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

theorem lastRepairSolo (m : i.matched k B r b) (own : j ∈ i.own) (used : j ∈ i.last.z.names)
    (firstFree : B = 28 → j ∉ i.first.touched) (off : j ∉ i.endSet) :
    MassBound (i.Observed k B bs w j) (i.point B w j) := by
  have f : (if B = 28 then i.first.point 28 j else 1) = 1 := by
    split
    next h => exact Leg.idle (firstFree h) _
    rfl
  have gone : j ∉ i.last.c.Z := fun h => off (mem_union_right _ h)
  rw [point,f,if_neg off,one_mul,mul_one]
  have info : B ≤ 32 ∧
      B+(if j ∈ i.late then 4 else 0) ≤ 32+(if j ∈ i.last.late then 4 else 0) := by
    obtain ⟨_,_,_,u⟩ := m
    rcases u with ⟨rfl,_⟩|⟨rfl,eq,_⟩
    · split_ifs <;> omega
    rw [late,eq]
    exact ⟨le_rfl,le_rfl⟩
  apply repairOnly info.1 info.1 le_rfl m own used gone info.2
  intro s c a
  obtain ⟨_,fin⟩ := closed a
  exact fin.fin.physical

theorem firstRepairSolo (m : i.matched k 28 r b) (own : j ∈ i.own) (used : j ∈ i.first.z.names)
    (lastFree : j ∉ i.last.touched) (off : j ∉ i.endSet) :
    MassBound (i.Observed k 28 bs w j) (i.point 28 w j) := by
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
  rw [point,if_pos rfl,Leg.idle lastFree,if_neg off,mul_one,mul_one]
  apply repairOnly (by decide) le_rfl (by decide) m own used gone le_rfl
  intro s c a
  obtain ⟨_,_,_,u⟩ := a
  exact u.elim (fun g => g.2.1) (fun g => by have := g.1; omega)

#print axioms lastRepairSolo
#print axioms firstRepairSolo
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
