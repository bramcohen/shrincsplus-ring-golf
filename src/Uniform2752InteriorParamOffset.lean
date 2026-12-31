import Uniform2752InteriorParamFamily
import Alias29ContactsKeys

/-! A selected helper must lie at one of the six noncentral offsets. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Contacts.GuardMask Paths Batch Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

theorem activeMask {H : Type} {m : H → ℕ} {l : List H} {i : ℕ}
    (ok : score m i l = 1) : ∀ x ∈ l, m x ≠ 0 := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    rw [score] at ok
    split at ok
    · contradiction
    rename_i grow
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · intro zero
      exact grow (by simp [zero])
    · exact ih ok y h

variable {k : Fin 3} {q : ℕ} {a : Bucket q} {r : Ticket} {x : Desc k q}

def endPos (k : Fin 3) (r : Ticket) := (Event.path k r).site 44
def endMask (k : Fin 3) (r x : Ticket) := mask (Event.terminal k x) (Event.terminal k r)
def offsets (k : Fin 3) (a : Bucket q) (r : Ticket) (i : Fin q) : Fin 6 :=
  if h : ∃ d : Fin 6, endPos k r + distance6 d = endPos k (a i) then h.choose else 0

theorem located (i : Fin q) (out : i ∉ centersAt k a r 44) (active : endMask k r (a i) ≠ 0) :
    endPos k r + distance6 (offsets k a r i) = endPos k (a i) := by
  have ne : endPos k (a i) ≠ endPos k r := fun eq =>
    out (mem_filter.mpr ⟨mem_univ _,congrArg Fin.val eq⟩)
  have aff : Affects (Event.terminal k (a i)) (Event.terminal k r) := by
    by_contra no
    exact active ((mask_eq_zero_iff _ _).mpr no)
  have loc := PhysicalRanks.loc ne (touchSupport (affectsTouch aff))
  obtain ⟨d,hd,eq⟩ := mem_image.mp loc
  have existsIndex : ∃ j : Fin 6, distance6 j = d := by
    simp only [PhysicalRanks.shifts,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  obtain ⟨j,rfl⟩ := existsIndex
  have present : ∃ z, endPos k r + distance6 z = endPos k (a i) := ⟨j,eq⟩
  rw [offsets,dif_pos present]
  exact present.choose_spec

namespace Source
variable {S : Source k q}

theorem paidOrder (nz : S.family.mass x a r ≠ 0) :
    Guard (Event.terminal k ∘ a) (Event.terminal k r) ∧
      orderMass (guardMin (Event.terminal k ∘ a) (Event.terminal k r)
        (centersAt k a r 44).toList) x.guardPerm ≠ 0 := by
  unfold Family.mass at nz
  split at nz
  · rename_i event
    refine ⟨(S.facts a r event.1 event.2).deep.1.2,?_⟩
    obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero nz
    have eq : fill (S.family.data a r).base (S.family.data a r).wit p = x := by
      by_contra no
      exact hp (if_neg no)
    rw [if_pos eq] at hp
    rw [← eq]
    unfold DrawData.weight at hp
    exact right_ne_zero_of_mul hp
  · exact (nz rfl).elim

theorem supportedOffset (nz : S.family.mass x a r ≠ 0)
    (i : Fin q) (mem : i ∈ x.guardPerm.toList) :
    endPos k r + distance6 (offsets k a r i) = endPos k (a i) := by
  obtain ⟨g,paid⟩ := paidOrder nz
  have grow := guardGrowth _ _ g _ paid
  refine located i ?_ (activeMask grow i mem)
  have valid := (guardMin_card _ _ (C := (centersAt k a r 44).toList) g).1
  unfold orderMass at paid
  split at paid
  · rename_i h
    rw [InjTuple.toList,List.mem_ofFn] at mem
    obtain ⟨j,rfl⟩ := mem
    exact fun hi => (mem_filter.mp valid).2.1 _ (h.2 j) (mem_toList.mpr hi)
  · exact (paid rfl).elim

end Source
#print axioms activeMask
#print axioms located
#print axioms Source.paidOrder
#print axioms Source.supportedOffset
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
