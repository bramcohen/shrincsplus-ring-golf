import Uniform2754OrderedRibbonProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.WordPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ} (j : Fin 11) (Y : Fin n → Run)


open Colors CarrierFinite

open Rolling CarrierAccept
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

def pool (central : Bool) := runList4.filter (fun r => (r.atSlot 0).central=central)

theorem rankKind (r : Run) (vs : List Visit) (y : Lane) (last : Bool) (ne : r≠.dark) :
    ((view r vs).advances last y=.centered ↔ (r.atSlot 0).central=true) ∧
    ((view r vs).advances last y=.a ↔ (r.atSlot 0).central=false) := by
  cases h : (r.atSlot 0).central <;> cases h' : (r.atSlot 3).live <;>
    simp [view,ne,h,h',Operation.advances]

variable {x : Colors.Chart n}

theorem kindAt (h : x.real g q f d M z) (i : Fin n) (hi : i∈participants x.run) :
    x.run i∈runList4 ∧ (z i=.centered ↔ ((x.run i).atSlot 0).central=true) ∧
      (z i=.a ↔ ((x.run i).atSlot 0).central=false) := by
  obtain ⟨b,⟨u,rfl,valid,rfl⟩,rfl⟩ := h
  change i∈participants u.run at hi
  have hr := Fintype.mem_piFinset.mp valid.1 i
  rw [if_pos hi] at hr
  exact ⟨hr,rankKind (u.run i) (u.visits g d i) (u.next i) (decide (d=32))
    (mem_filter.mp hi).2⟩

theorem centerPool (h : x.real g q f d M z) :
    ∀ r∈(anon z x).strip.centers,r∈pool true := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have mem : i∈find z .centered := by simpa using hi
  have v := kindAt h i (by rw [participants_eq h]; exact mem_union_left _ mem)
  exact mem_filter.mpr ⟨v.1,v.2.1.mp (mem_filter.mp mem).2⟩

theorem freshPool (h : x.real g q f d M z) :
    ∀ r∈(anon z x).strip.fresh,r∈pool false := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have mem : i∈x.new z := by simpa using hi
  have v := kindAt h i (mem_inter.mp mem).2
  exact mem_filter.mpr ⟨v.1,v.2.2.mp (mem_filter.mp (mem_inter.mp mem).1).2⟩

#print axioms centerPool
#print axioms freshPool
end Coins.Account.WordPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
