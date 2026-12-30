import Uniform2752MarkedSweep

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
open _root_.Uniform2752.Spill (hits)

variable {q : ℕ}

/-- Count coordinates at the start of one of the first nine blocks. -/
def entering (c : Tests q) (a : Bucket q) (r : Ticket) (b : Fin 9) : ℕ :=
  if b.val = 0 then (hits (c.first r) a).card
  else if b.val = 1 then (hits (c.second r) a).card
  else (hits (c.center r ⟨b.val-2, by omega⟩) a).card

def arrivals (c : Tests q) (a : Bucket q) (r : Ticket) (b : Fin 9) : ℕ :=
  (hits (c.edge r ⟨b.val,by omega⟩) a).card

theorem arrivals_zero (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9)
    (hb : b.val = 0) : arrivals (physical k q) a r b = 0 := by
  have z : (⟨b.val, by omega⟩ : Fin 11) = 0 := Fin.ext hb
  simp only [arrivals,z,physical,block_zero,hits,notMem_empty,filter_false,card_empty]

/-- The block exit count after removing the two free exits when applicable.
The arrivals coordinate includes any compulsory arrival. -/
def adjusted (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) (survivors : ℕ) : ℕ :=
  entering (physical k q) a r b + arrivals (physical k q) a r b - survivors -
    (if k.val = 0 ∧ b.val = 0 then 2 else 0)

theorem adjusted_bound (k : Fin 3) (a : Bucket q) (r : Ticket)
    (sweep : Bool) (h : if sweep then sweepAllowed (physical k q) a r
                        else allowed (physical k q) a r)
    (b : Fin 9) (survivors : ℕ) :
    adjusted k a r b survivors ≤ if sweep then 29 else 33 := by
  have e : arrivals (physical k q) a r b ≤ 14 := by
    by_contra! hi
    have ex : ∃ i, 15 ≤ (hits ((physical k q).edge r i) a).card :=
      ⟨⟨b.val,by omega⟩,hi⟩
    cases sweep <;> exact h (Or.inr (Or.inr (Or.inr ex)))
  unfold adjusted entering
  split
  · rename_i hb
    rw [arrivals_zero k a r b hb]
    cases sweep <;> simp only [Bool.false_eq_true,if_false,if_true] at h ⊢ <;>
      simp only [allowed,sweepAllowed,not_or] at h <;> omega
  · split
    · cases sweep <;> simp only [Bool.false_eq_true,if_false,if_true] at h ⊢ <;>
        simp only [allowed,sweepAllowed,not_or] at h <;> omega
    · have l : (hits ((physical k q).center r ⟨b.val-2,by omega⟩) a).card ≤ 12 := by
        by_contra! hi
        cases sweep <;> exact h (Or.inr (Or.inr (Or.inl ⟨⟨b.val-2,by omega⟩,hi⟩)))
      split_ifs <;> omega

/-- The optional endpoint 4 refines the ordinary interval (3,5]. -/
def endpoints (sweep extra : Bool) : Finset ℕ :=
  {1,2,3,5,8,13,20,if sweep then 29 else 33} ∪ (if extra then {4} else ∅)

def bracket (D : Finset ℕ) (m e : ℕ) : Prop :=
  m ≤ e ∧ ∀ f ∈ D, m ≤ f → e ≤ f

theorem unique_bracket {D : Finset ℕ} {m : ℕ} (h : ∃ e ∈ D, m ≤ e) :
    ∃! e, e ∈ D ∧ bracket D m e := by
  let S := D.filter (m ≤ ·)
  have ne : S.Nonempty := by
    obtain ⟨e,he,le⟩ := h
    exact ⟨e,mem_filter.mpr ⟨he,le⟩⟩
  obtain ⟨hd,le⟩ := mem_filter.mp (min'_mem S ne)
  have least : ∀ f ∈ D, m ≤ f → S.min' ne ≤ f :=
    fun f hf hm => min'_le S f (mem_filter.mpr ⟨hf,hm⟩)
  exact ⟨S.min' ne,⟨hd,le,least⟩,fun f hf =>
    le_antisymm (hf.2.2 _ hd le) (least f hf.1 hf.2.1)⟩

theorem bracket_iff {D : Finset ℕ} {a e : ℕ} (ha : a ∈ D) (lt : a < e)
    (prev : ∀ f ∈ D, f < e → f ≤ a) (m : ℕ) :
    bracket D m e ↔ a < m ∧ m ≤ e := by
  constructor
  · intro h
    exact ⟨lt_of_not_ge (fun z => (not_le.mpr lt) (h.2 a ha z)),h.1⟩
  · rintro ⟨lo,hi⟩
    exact ⟨hi,fun f hf hm => le_of_not_gt (fun l => (not_le.mpr lo) (hm.trans (prev f hf l)))⟩

#print axioms adjusted_bound
#print axioms unique_bracket
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
