import Uniform2754ChainRepairSequence
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {A : Finset (Fin n)} {r : Fin n → Run} {i : Fin n}
    {Y : Wide.Repair.Offer (Fin n)} {t : Wide.Ticket}

def booked (Y : Wide.Repair.Offer (Fin n)) (i : Fin n) : Option Wide.Ticket :=
  if e : ∃ t,(i,t)∈Y.flatten then some e.choose else none

theorem bookedSome (e : booked Y i=some t) : (i,t)∈Y.flatten := by
  unfold booked at e;split at e
  · rename_i p
    rw [←Option.some.inj e]
    exact p.choose_spec
  contradiction

theorem bookedNone (e : booked Y i=none) : i∉marksOf Y := by
  intro k
  obtain ⟨⟨j,t⟩,m,h⟩ := List.mem_map.mp (List.mem_toFinset.mp k)
  change j=i at h
  subst j
  rw [booked,dif_pos (show ∃ t,(i,t)∈Y.flatten from ⟨_,m⟩)] at e
  contradiction

theorem traced (m : r∈traces A) : (r i).valid ∧ (r i≠.dark ↔ i∈A) := by
  have e := Fintype.mem_piFinset.mp m i
  by_cases k : i∈A
  · rw [if_pos k] at e
    refine ⟨(mem_filter.mp e).2,iff_of_true ?_ k⟩
    intro u
    rw [u] at e
    simp [runList4] at e
  rw [if_neg k,mem_singleton] at e
  simp [e,k,Run.valid]

theorem firstTrue : i∈first r ↔ ((r i).atSlot 0).central=true := by simp [first]
theorem finalTrue : i∈final r ↔ ((r i).atSlot 3).live=true := by simp [final]
#print axioms traced
#print axioms bookedNone
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

