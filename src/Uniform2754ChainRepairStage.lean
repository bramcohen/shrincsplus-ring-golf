import Uniform2754ChainRepairOffset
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

namespace Timing
variable {q z s u : ℕ} {i : Fin n} {ys : OrderedOffers n} {b : Bucket n}
def stage (B : ℕ) (ys : OrderedOffers n) (i : Fin n) (u : ℕ) :=
  if B=28 ∧ (i∈marksOf ys.1 ∨ u<32) then 28
  else if i∈marksOf ys.2 ∨ u<36 then 32 else 36

def moment (k : Fin 3) (x : Ticket) (b : Bucket n) (ys : OrderedOffers n)
    (i : Fin n) (s u : ℕ) :=
  if s=28 then onTime k x b 28 ys.1 i u ∧ i∈paidHere k x b 28 ys.1
  else if s=32 then onTime k x b 32 ys.2 i u ∧ i∈paidHere k x b 32 ys.2
  else exposedAt 36 (Event.path k x) (Event.path k (b i)) u

theorem hereStage {Y : Wide.Repair.Offer (Fin n)} (h : onTime k x b s Y i u) :
    s≤u ∧ (i ∈ marksOf Y ∨ u < s+4) := by
  rw [onTime] at h
  split at h
  · exact ⟨h.1,Or.inr h.2.1⟩
  obtain ⟨t,m,e⟩ := h
  exact ⟨by omega,Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,rfl⟩))⟩

theorem stageEq (h : whenPaid k B x b ys i u) :
    moment k x b ys i (stage B ys i u) u := by
  rw [whenPaid] at h
  split at h
  · rename_i pr
    have a : B=28 ∧ (i∈marksOf ys.1 ∨ u<32) := ⟨pr.1,(hereStage h).2⟩
    rw [stage,if_pos a,moment,if_pos rfl]
    exact ⟨h,pr.2⟩
  rename_i pr
  have absent (l : 32≤u) : ¬(B=28 ∧ (i∈marksOf ys.1 ∨ u<32)) := by
    rintro ⟨a,m|m⟩
    · exact pr ⟨a,mem_union.mpr (Or.inr m)⟩
    omega
  split at h
  · rename_i p
    rw [stage,if_neg (absent (hereStage h).1),if_pos (hereStage h).2]
    exact ⟨h,p⟩
  rename_i p
  have l : 36≤u := h.1
  have nm : i∉marksOf ys.2 := fun w => p (mem_union.mpr (Or.inr w))
  rw [stage,if_neg (absent (by omega)),if_neg (not_or.mpr ⟨nm,not_lt.mpr l⟩)]
  exact h.2
theorem splitStage {Y : Wide.Repair.Offer (Fin n)} (l : s+4≤36)
    (fit : Wide.Repair.fits q z k b x s Y)
    (h : onTime k x b s Y i u) :
    if i∈marksOf Y then ∀ t : Wide.Ticket,(i,t)∈Y.flatten → u=s+t.d.val+1+t.j
    else exposedAt s (Event.path k x) (Event.path k (b i)) u ∧ u≤ s+9 := by
  rw [onTime] at h
  split at h
  · rename_i a
    rw [if_neg (disjoint_left.mp fit.shape.1 a)]
    exact ⟨firstLit h l,by have := h.2.1;omega⟩
  obtain ⟨t,m,e⟩ := h
  have h : i∈marksOf Y := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,rfl⟩)
  rw [if_pos h]
  intro t' mt
  have same : (i,t)=(i,t') := List.inj_on_of_nodup_map fit.1.distinct.1 m mt rfl
  cases same
  exact e

def picked (s : ℕ) (ys : OrderedOffers n) : Wide.Repair.Offer (Fin n) :=
  if s=28 then ys.1 else if s=32 then ys.2 else []

theorem condition (v : viable q z B k x b ys) (h : whenPaid k B x b ys i u) :
    let t := stage B ys i u
    if i∈marksOf (picked t ys) then
      ∀ w : Wide.Ticket,(i,w)∈(picked t ys).flatten → u=t+w.d.val+1+w.j
    else exposedAt t (Event.path k x) (Event.path k (b i)) u ∧ u≤t+9 := by
  have e := stageEq h
  dsimp only
  generalize ht : stage B ys i u=t at e ⊢
  rw [stage] at ht
  split at ht
  · rename_i pr
    subst t
    have a := v.2
    rw [if_pos pr.1] at a
    exact splitStage (by decide) a e.1
  split at ht
  · subst t
    exact splitStage (by decide) v.1 e.1
  subst t
  rw [if_neg (by simp [picked,marksOf])]
  exact ⟨e,show u≤45 from e.2.1⟩
#print axioms condition

end Timing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

