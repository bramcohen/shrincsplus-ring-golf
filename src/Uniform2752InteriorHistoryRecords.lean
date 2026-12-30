import Uniform2752InteriorHistoryPrefix
import Uniform2752InteriorBandLastRecord

/-! A prefix determines the most recent occurrence of each label.
Two distinct labels cannot claim the same released record. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Replay
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι Λ : Type} {S : Finset ι} {rank : ι → ℕ} {y : ι} {f g : ι → Λ}

def past (S : Finset ι) (rank : ι → ℕ) (y : ι) (f : ι → Λ) (l : Λ) :=
  S.filter fun x => rank x < rank y ∧ f x = l

def latest (S : Finset ι) (rank : ι → ℕ) (y : ι) (f : ι → Λ) (l : Λ) : Option ι :=
  if h : (past S rank y f l).Nonempty then
    some (Classical.choose (exists_max_image (past S rank y f l) rank h))
  else none

theorem latest_agrees (pre : agrees S rank y f g) (l : Λ) :
    latest S rank y f l = latest S rank y g l := by
  have eq : past S rank y f l = past S rank y g l := by
    ext x
    simp only [past,mem_filter]
    exact ⟨fun ⟨hx,lt,e⟩ => ⟨hx,lt,(pre x hx lt).symm.trans e⟩,
      fun ⟨hx,lt,e⟩ => ⟨hx,lt,(pre x hx lt).trans e⟩⟩
  unfold latest
  rw [eq]

theorem latest_spec {l : Λ} {x : ι} (h : latest S rank y f l = some x) :
    x ∈ S ∧ rank x < rank y ∧ f x = l ∧
      ∀ z ∈ S, rank x < rank z → rank z < rank y → f z ≠ l := by
  unfold latest at h
  split at h
  · rename_i has
    obtain rfl := Option.some.inj h
    obtain ⟨mem,top⟩ := Classical.choose_spec (exists_max_image (past S rank y f l) rank has)
    obtain ⟨inS,lt,lab⟩ := mem_filter.mp mem
    exact ⟨inS,lt,lab,fun z hz gt low e =>
      gt.not_ge (top z (mem_filter.mpr ⟨hz,low,e⟩))⟩
  · contradiction

theorem latest_none {l : Λ} :
    latest S rank y f l = none ↔ ∀ x ∈ S, rank x < rank y → f x ≠ l := by
  unfold latest
  split
  · rename_i h
    obtain ⟨x,hx⟩ := h
    obtain ⟨mem,lt,e⟩ := mem_filter.mp hx
    exact iff_of_false (by simp) (fun bad => bad x mem lt e)
  · rename_i h
    exact iff_of_true rfl (fun x hx lt e => h ⟨x,mem_filter.mpr ⟨hx,lt,e⟩⟩)

theorem latest_unique {l m : Λ} {x : ι}
    (a : latest S rank y f l = some x) (b : latest S rank y f m = some x) : l = m :=
  (latest_spec a).2.2.1.symm.trans (latest_spec b).2.2.1

theorem latest_eq {l : Λ} {x : ι} (inj : Set.InjOn rank S)
    (mem : x ∈ S) (lt : rank x < rank y) (lab : f x = l)
    (last : ∀ z ∈ S, rank x < rank z → rank z < rank y → f z ≠ l) :
    latest S rank y f l = some x := by
  cases e : latest S rank y f l with
  | none => exact ((latest_none.mp e) x mem lt lab).elim
  | some a =>
    obtain ⟨ha,low,eq,top⟩ := latest_spec e
    rcases lt_trichotomy (rank a) (rank x) with h|h|h
    · exact (top x mem h lt lab).elim
    · exact congrArg some (inj ha mem h)
    · exact (last a ha h low eq).elim

#print axioms latest_agrees
#print axioms latest_spec
#print axioms latest_none
#print axioms latest_unique
#print axioms latest_eq
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Replay
