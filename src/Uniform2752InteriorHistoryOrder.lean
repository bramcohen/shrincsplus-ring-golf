import Uniform2752InteriorBandExclusion
import Uniform2752InteriorBandEdges
import Uniform2752InteriorHistoryReplay

open scoped Classical
set_option autoImplicit false

/-! A numerical key for the stable block reordering. Only post-first
requests still in their own block can cross another contact. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
open Finset
noncomputable section
set_option maxHeartbeats 800000

open BandSites

def postpone (j : Slot) (r : Role) : Bool :=
  match r with
  | .direct t | .outer t | .marker t _ => decide (j < t ∧ t.val/4 = r.date/4)
  | _ => false

def phase (j : Slot) (r : Role) : ℕ :=
  8 * (r.date/4) + (if postpone j r then 4 else 0) + r.date%4

theorem phase_bounds (j : Slot) (r : Role) :
    8 * (r.date/4) ≤ phase j r ∧ phase j r < 8 * (r.date/4 + 1) := by
  unfold phase
  split <;> omega

theorem phase_before {j : Slot} {r t : Role} (lt : r.date/4 < t.date/4) :
    phase j r < phase j t := by
  have hr := (phase_bounds j r).2
  have ht := (phase_bounds j t).1
  omega

theorem phase_cross {j : Slot} {r t : Role} (lt : r.date < t.date)
    (inv : phase j t ≤ phase j r) :
    postpone j r = true ∧ postpone j t = false ∧ t.date ≤ r.date+3 := by
  have same : r.date/4 = t.date/4 := by
    by_contra ne
    exact inv.not_gt (phase_before (by omega : r.date/4 < t.date/4))
  unfold phase at inv
  cases h : postpone j r <;> cases k : postpone j t <;> simp [h,k] at inv ⊢ <;> omega

theorem arrival_before {j : Slot} {r t : Role}
    (a : postpone j r = false) (b : postpone j t = true)
    (same : r.date/4 = t.date/4) : phase j r < phase j t := by
  simp only [phase,a,b,Bool.false_eq_true,if_false,if_true]
  omega

variable {ι Λ : Type} {n : ℕ} (j : Slot) (role : ι → Role) (tag : ι → Fin n)

def sweepRank (x : ι) := phase j (role x) * n + (tag x).val

theorem rank_lt {x y : ι} (lt : phase j (role x) < phase j (role y)) :
    sweepRank j role tag x < sweepRank j role tag y := by
  have h := Nat.mul_le_mul_right n (show (phase j (role x)).succ ≤ phase j (role y) from lt)
  rw [Nat.succ_mul] at h
  unfold sweepRank
  have := (tag x).isLt
  omega

theorem rank_inj {S : Finset ι} (inj : Set.InjOn tag S) :
    Set.InjOn (sweepRank j role tag) S := by
  intro x hx y hy eq
  rcases lt_trichotomy (phase j (role x)) (phase j (role y)) with h|h|h
  · exact ((rank_lt j role tag h).ne eq).elim
  · unfold sweepRank at eq
    rw [h] at eq
    exact inj hx hy (Fin.ext (Nat.add_left_cancel eq))
  · exact ((rank_lt j role tag h).ne eq.symm).elim

theorem label_order {tape : Tape Λ} {recOf : ι → Record Λ} {x y : ι}
    (dx : (recOf x).date = (role x).date) (dy : (recOf y).date = (role y).date)
    (frame : postpone j (role x) = true → postpone j (role y) = false →
      (role y).date ≤ (role x).date + 3 → Framed tape (recOf x) (recOf y))
    (same : (recOf x).label = (recOf y).label) (lt : (role x).date < (role y).date) :
    sweepRank j role tag x < sweepRank j role tag y := by
  apply rank_lt
  by_contra! inv
  obtain ⟨a,b,h⟩ := phase_cross lt inv
  exact (frame a b h).distinct (by omega) (by omega) same

#print axioms phase_bounds
#print axioms phase_before
#print axioms phase_cross
#print axioms arrival_before
#print axioms rank_lt
#print axioms rank_inj
#print axioms label_order
end

/-! Exclusion sets common to all completions of the same prefix.
The end-center case uses two different arguments on either side
of the block boundary. -/
noncomputable section
open Finset
set_option maxHeartbeats 800000

variable {Λ ι : Type} {tape : Tape Λ} {target : ℕ → Fin 2049}
    {s a : ℕ} {z : Fin 2049}

theorem earlier_slot {C : Finset Λ} (center : centered tape target a C)
    (site : Ordinary tape target s z) (lo : a ≤ s) (hi : s ≤ a+4) :
    ∀ l ∈ C, tape.pos l s ≠ z :=
  fun l hl => site.excludes (center l hl) lo (by omega)

theorem extra_exclusion {C earlier : Finset Λ}
    (center : centered tape target a C)
    (site : Ordinary tape target s z) (lo : a ≤ s) (hi : s < a+4)
    (past : ∀ l ∈ earlier, ∃ t, a ≤ t ∧ t ≤ s ∧ Ordinary tape target t (tape.pos l t))
    {l : Λ} (hit : tape.pos l s = z) (distinct : l ∉ earlier) :
    (C ∪ earlier).card = C.card + earlier.card ∧ l ∉ C ∪ earlier := by
  have dis : Disjoint C earlier := by
    refine disjoint_left.mpr fun i hC he => ?_
    obtain ⟨t,atT,ts,ord⟩ := past i he
    exact ord.excludes (center i hC) atT (by omega) rfl
  refine ⟨card_union_of_disjoint dis,fun mem => ?_⟩
  exact (mem_union.mp mem).elim
    (fun h => site.excludes (center l h) lo (by omega) hit) distinct

theorem later_slot {C : Finset Λ} {x : Record Λ}
    (center : centered tape target (a+4) C)
    (site : Ordinary tape target s z) (lo : a ≤ s) (hi : s ≤ a+12)
    (atDate : x.date = s) (atSite : tape.pos x.label s = z)
    (early : s < a+4 → ∀ i ∈ C, tape.pos i s = target s ∨
      ∃ y : Record Λ, y.label = i ∧ s ≤ y.date ∧ y.date < a+4 ∧
        (s = y.date → x.label ≠ i) ∧ (s < y.date → Framed tape x y)) :
    x.label ∉ C := by
  by_cases late : a+4 ≤ s
  · exact fun h => site.excludes (center x.label h) late (by omega) atSite
  refine ending_exclusion atDate atSite site ?_
  intro i hiC
  rcases early (by omega) i hiC with c|⟨y,h,lt,up,tie,fr⟩
  · exact Or.inl ⟨s,le_rfl,by omega,c⟩
  · exact Or.inr ⟨y,h,lt,by omega,tie,fr⟩

/-- An already named token set is invariant under extension. -/
theorem named_prefix {S T : Finset ι} {rank : ι → ℕ} {y : ι} {f g : ι → Λ}
    (pre : Labels.Replay.agrees S rank y f g)
    (named : ∀ x ∈ T, x ∈ S ∧ rank x < rank y) :
    T.image f = T.image g :=
  Finset.image_congr (fun x hx => pre x (named x hx).1 (named x hx).2)

theorem impossible {E : Finset Λ} [Fintype Λ] {d : ℕ}
    (enough : d ≤ E.card) (full : Fintype.card Λ ≤ d) (l : Λ) : l ∈ E := by
  have e : E = univ := eq_of_subset_of_card_le (subset_univ E)
    (by rw [card_univ]; exact full.trans enough)
  rw [e]
  exact mem_univ _

#print axioms earlier_slot
#print axioms extra_exclusion
#print axioms later_slot
#print axioms named_prefix
#print axioms impossible
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
