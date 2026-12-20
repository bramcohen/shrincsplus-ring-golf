import Uniform2754LatePrefixLegal
import Uniform2754LatePrefixLast
import Uniform2754LatePrefixInventory

/-! Busy lanes are active or pending. A single use adds an observation
now, and a pair adds two pending positions for the next date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

def waiting (tr : Trace n j) (t : ℕ) := univ.filter fun i => pending tr i t

def singles (tr : Trace n j) (t : ℕ) := univ.filter fun i => singleAt tr i t

def busy (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  active k x y tr t ∪ waiting tr t

def touched (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  busy k x y tr t ∪ singles tr t

def newUses (tr : Trace n j) (t : ℕ) := singles tr t ∪ waiting tr (t+1)

def observed (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) (i : Fin n) :=
  lastObs (central k x y i) (logAt tr i) t

theorem mem_active :
    i ∈ active k x y tr t ↔ live (central k x y i) (logAt tr i) t :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem mem_touched :
    i ∈ touched k x y tr t ↔ seen (central k x y i) (logAt tr i) (t+1) := by
  simp only [touched,busy,mem_active,waiting,singles,mem_union,mem_filter,mem_univ,true_and,
    seen,live,logAt]
  tauto

theorem observed_next (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :
    observed k x y tr (t+1) = observedAt t (observed k x y tr t) (touched k x y tr t) := by
  funext i
  unfold observed observedAt lastObs
  rw [finalDate]
  by_cases h : i ∈ touched k x y tr t
  · rw [if_pos h,if_pos (mem_touched.mp h)]
  · rw [if_neg h,if_neg (mt mem_touched.mpr h)]

theorem active_next :
    i ∈ active k x y tr (t+1) ↔ i ∈ touched k x y tr t ∧ central k x y i (t+1) := by
  rw [mem_touched]
  exact mem_active

theorem observation_cover (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :
    busy k x y tr (t+1) ∪ touched k x y tr t = busy k x y tr t ∪ newUses tr t := by
  ext i
  have sub : i ∈ active k x y tr (t+1) → i ∈ touched k x y tr t :=
    fun h => (active_next.mp h).1
  simp only [newUses,touched,busy,mem_union] at sub ⊢
  tauto

theorem waiting_zero (tr : Trace n j) : waiting tr 0 = ∅ := by simp [waiting,pending]

theorem active_zero (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) :
    active k x y tr 0 = univ.filter (fun i => Event.owner k (y i) = Event.owner k x) := by
  ext i
  simp only [active,mem_filter,live,seen,true_and,mem_univ]
  change (⟨(Event.owner k (y i)).val,_⟩ : Site) = ⟨(Event.owner k x).val,_⟩ ↔ _
  simp only [Fin.ext_iff]

#print axioms observed_next
#print axioms observation_cover
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
