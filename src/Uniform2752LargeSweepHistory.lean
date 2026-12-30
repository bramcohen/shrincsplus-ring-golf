import Uniform2752LargeSweepChronology

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {L X : Type} [DecidableEq L] [DecidableEq X]

/-- Each label remembers its latest prescription. A site belongs to
at most one label. -/
def History (L X : Type) := {f : L → Option X // distinct f}

def History.blank : History L X := ⟨fun _ => none,by simp [distinct]⟩

def History.update (s : History L X) (l : L) (x : X) : History L X :=
  ⟨fun j => if j = l then some x else if s.val j = some x then none else s.val j, by
    intro i j y hi hj
    by_cases a : i = l
    · subst i
      simp at hi
      subst y
      by_contra ne
      have h : j ≠ l := Ne.symm ne
      by_cases p : s.val j = some x <;> simp [h,p] at hj
    · by_cases b : j = l
      · subst j
        simp at hj
        subst y
        by_cases p : s.val i = some x <;> simp [a,p] at hi
      · simp only [if_neg a] at hi
        simp only [if_neg b] at hj
        split at hi
        · contradiction
        split at hj
        · contradiction
        exact s.property i j y hi hj⟩

theorem History.old (s : History L X) (l j : L) (x y : X)
    (eq : (s.update l x).val j = some y) (ne : x ≠ y) :
    j ≠ l ∧ s.val j = some y := by
  simp only [update] at eq
  split at eq
  · exact absurd (Option.some.inj eq) ne
  next h =>
    split at eq
    · contradiction
    · exact ⟨h,eq⟩

def History.before (s : History L X) (stamp : X → ℕ) (t : ℕ) :=
  ∀ j y, s.val j = some y → stamp y < t

theorem History.advance (s : History L X) (stamp : X → ℕ) (t : ℕ) (l : L) (x : X)
    (hs : s.before stamp t) (hx : stamp x = t) :
    (s.update l x).before stamp (t+1) := by
  intro j y hy
  by_cases h : x = y
  · subst y; omega
  · exact Nat.lt_succ_of_lt (hs j y (s.old l j x y hy h).2)
variable {X L : Type} [Fintype L] [DecidableEq X] [DecidableEq L]

/-- The ordering stamp counts prescriptions, including ties. The actual
turns used for transition costs may differ from the stamps. -/
structure Visit (L X : Type) [Fintype L] where
  site : X
  cost : History L X → L → ℚ
  basic : History L X → L → ℚ
  base : ℚ
  extra : X → ℚ
  hc : ∀ s l, 0 ≤ cost s l
  hb : ∀ s l, 0 ≤ basic s l
  he : ∀ x, 0 ≤ extra x
  pos : 0 ≤ base
  total : ∀ s, ∑ l, basic s l ≤ base
  bound : ∀ s l, cost s l ≤ basic s l + (s.val l).elim 0 extra

def Visit.record (v : Visit L X) : Records (History L X) L X where
  prev s := s.val
  unique s := s.property
  next s l := s.update l v.site
  cost := v.cost
  basic := v.basic
  base := v.base
  extra := v.extra
  hc := v.hc
  hb := v.hb
  he := v.he
  pos := v.pos
  total := v.total

theorem visits_priced (vs : List (Visit L X)) (s : History L X) :
    priced (vs.map Visit.record) s := by
  induction vs generalizing s with
  | nil => trivial
  | cons v vs ih => exact fun l => ⟨v.bound s l,ih _⟩

theorem visits_order {n : ℕ} (v : Fin n → Visit L X) (stamp : X → ℕ)
    (s : History L X) (t : ℕ) (hs : s.before stamp t)
    (time : ∀ i, stamp (v i).site = t + i.val) :
    chronological stamp (List.ofFn fun i => (v i).record) s t := by
  induction n generalizing s t with
  | zero => simp [chronological]
  | succ n ih =>
    rw [List.ofFn_succ,chronological]
    have hx : stamp (v 0).site = t := by simpa using time 0
    refine ⟨hs,fun l => ⟨ih (fun i => v i.succ) _ _ (s.advance stamp t l _ hs hx) ?_,?_⟩⟩
    · intro i
      rw [time,Fin.val_succ]
      omega
    · intro w hw j x h old
      have inList : w ∈ List.ofFn (fun i : Fin n => (v i.succ).record) :=
        List.mem_of_mem_head? hw
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inList
      exact s.old l j (v 0).site x h (by intro eq; rw [← eq,hx] at old; omega)

theorem visits_cap {n : ℕ} (v : Fin n → Visit L X) (s : History L X) :
    priced (List.ofFn fun i => (v i).record) s := by
  simpa [List.map_ofFn,Function.comp_def] using visits_priced (List.ofFn v) s

#print axioms visits_order
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
