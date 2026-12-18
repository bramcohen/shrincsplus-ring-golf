import Uniform2754OrdinaryHistoryArrivalSweep
import Uniform2754OrdinaryHistoryPrefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {g : H → Status}
    {f : Fin 4 → Bool} {l : H → Role}

def regular (b : ℕ) : Status → Prop
  | .pending | .centered => True
  | .released a i r m => a < b ∧ i < 4 ∧ Available r i m

def domain (b : ℕ) (g : H → Status) := ∀ j,regular b (g j)

theorem empty (u b : ℕ) {v : Status} (h : regular b v) :
    History (X:=Empty) Empty.elim (u:=u) Empty.elim (signPath false) ∅ b 0 v := by
  have nil {K : Type} (key : Empty → K) (n : ℕ) :
      Sparse Empty.elim key ∅ n 0 := by
    intro T sub _
    simp [show T=∅ from subset_empty.mp sub]
  refine ⟨by simp,?_⟩
  cases v with
  | centered => exact nil _ _
  | pending => simp only [zero_div]; exact ⟨nil _ _,by simp⟩
  | released a i r m =>
    refine ⟨?_,h.1,h.2.1,h.2.2,by simp,by simp⟩
    rw [zero_div]
    exact nil _ _

theorem activeValid : ∀ s : Fin 5,∀ r ∈ Run.dark :: active s.val,r.finalBit ≤ 4 := by
  decide +kernel
theorem centerValid : ∀ r ∈ rootRuns,r.finalBit ≤ 4 := by decide +kernel
theorem reservedValid : ∀ i : Fin 4,∀ o d : Bool,
    ∀ r ∈ Choice.reserved i.val o d,r.shape.finalBit ≤ 4 := by decide +kernel

theorem edge {v : Status} {s : Role} {r : Choice} (h : r ∈ offers v u b f s) :
    r.shape.finalBit ≤ 4 := by
  cases s with
  | none =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    rw [menu] at hr
    split at hr
    · exact centerValid _ hr
    exact activeValid ⟨starts u b,by unfold starts;split_ifs <;> omega⟩ r hr
  | some p =>
    obtain ⟨i,o⟩ := p
    rw [offers] at h
    split at h
    · contradiction
    exact reservedValid i o (f i) r h

omit [Fintype H] [DecidableEq H] in
theorem next (h : domain b g) (i : Choices g u b f l) :
    domain (b+1) (afterwards b g defer (picked i)) := by
  intro j
  have old := h j
  have z := edge ((offers (g j) u b f (l j)).get_mem (i j))
  have e : (picked i j).shape.finalBit ≤ 4 := z
  unfold afterwards Status.after
  split
  · cases he : g j <;> simp [regular,he] at old ⊢
    exact ⟨by omega,old.2⟩
  split
  · trivial
  exact ⟨by omega,by omega,safeDefer _ _⟩

omit [DecidableEq H] in
theorem obligated {m : Mask} {a : Labeling m H} (i : Choices g u b f (role a)) :
    m.card*2 ≤ count g (picked i) := by
  rw [←roleNumber a]
  apply card_le_card
  intro j hj
  have nr := (mem_filter.mp hj).2
  have e : picked i j ∈ offers (g j) u b f (role a j) := List.get_mem ..
  cases he : role a j with
  | none => contradiction
  | some p =>
    obtain ⟨t,o⟩ := p
    rw [he,offers] at e
    split at e
    · contradiction
    rename_i h
    exact mem_filter.mpr ⟨mem_univ _,Bool.eq_false_iff.mpr (not_or.mp h).1,
      (reserveList t o (f t)).2 _ e⟩

#print axioms empty
#print axioms next
#print axioms obligated
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
