import Uniform2754HighSourceOrderedEventBStatus
/-!
The leaf `resolveSites` (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive.  Pure offset arithmetic on `step x b = (2 x + b) mod 2049`.

A helper at site `s` on date `t` resolves day `t` only if `s` is a parent of the target's sibling `Sibling (path x) t`, and arrives on the target's site at `t + 1` only if `s` is a parent of `(path x).site (t + 1)`.
`parents σ` has at most two elements (`step · b` is injective for each `b`, 2049 being odd).  So `Sres d = parents (Sibling (path x) (t0 + d))` and `Sarr d = parents ((path x).site (t0 + d + 1))` serve every `Hi`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

theorem step_inj (b : Bool) {s s' : Site} (h : step s b = step s' b) : s = s' := by
  have h1 : (2 * s.val + b.toNat) % 2049 = (2 * s'.val + b.toNat) % 2049 := Fin.val_eq_of_eq h
  have h2 : 2 * s.val ≡ 2 * s'.val [MOD 2049] := Nat.ModEq.add_right_cancel' b.toNat h1
  have h3 : s.val ≡ s'.val [MOD 2049] := Nat.ModEq.cancel_left_of_coprime (by norm_num) h2
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h3 s.isLt s'.isLt)

/-- The sites that step to `σ` (by either direction bit). -/
def parents (σ : Site) : Finset Site :=
  (Finset.univ.filter fun s => step s false = σ) ∪ (Finset.univ.filter fun s => step s true = σ)

theorem parents_card (σ : Site) : (parents σ).card ≤ 2 := by
  have h1 : (Finset.univ.filter fun s : Site => step s false = σ).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    rw [Finset.mem_filter] at ha hb
    exact step_inj false (ha.2.trans hb.2.symm)
  have h2 : (Finset.univ.filter fun s : Site => step s true = σ).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    rw [Finset.mem_filter] at ha hb
    exact step_inj true (ha.2.trans hb.2.symm)
  exact (Finset.card_union_le _ _).trans (by omega)

theorem mem_parents_of (s : Site) (b : Bool) (σ : Site) (h : step s b = σ) : s ∈ parents σ := by
  unfold parents
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  cases b
  · exact Or.inl ⟨Finset.mem_univ _, h⟩
  · exact Or.inr ⟨Finset.mem_univ _, h⟩

variable (k : Fin 3) (x : Ticket)

theorem resolves_site_mem (y : Ticket) (t : ℕ) (h : resolves k x y t) :
    (Event.path k y).site t ∈ parents (Sibling (Event.path k x) t) := by
  rcases h with h | ⟨h, _⟩
  · rw [site_succ k y t] at h
    exact mem_parents_of _ _ _ h
  · rw [sib_eq k y t] at h
    exact mem_parents_of _ _ _ h

theorem arrive_site_mem (y : Ticket) (t : ℕ) (h : onS k x y (t + 1)) :
    (Event.path k y).site t ∈ parents ((Event.path k x).site (t + 1)) := by
  have h' : (Event.path k y).site (t + 1) = (Event.path k x).site (t + 1) := h
  rw [site_succ k y t] at h'
  exact mem_parents_of _ _ _ h'

/-- **`resolveSites`.**  The site sets of `bBounds_alias`, for every `Hi`. -/
theorem resolveSites (t0 : ℕ) :
    ∃ Sres Sarr : Fin 4 → Finset Site, (∀ d, (Sres d).card ≤ 2) ∧ (∀ d, (Sarr d).card ≤ 2) ∧
      (∀ y : Ticket, ∀ d : Fin 4, resolves k x y (t0 + d.val) →
        (Event.path k y).site (t0 + d.val) ∈ Sres d) ∧
      (∀ y : Ticket, ∀ d : Fin 4, onS k x y (t0 + (d.val + 1)) →
        (Event.path k y).site (t0 + d.val) ∈ Sarr d) :=
  ⟨fun d => parents (Sibling (Event.path k x) (t0 + d.val)),
   fun d => parents ((Event.path k x).site (t0 + d.val + 1)),
   fun d => parents_card _, fun d => parents_card _,
   fun y d h => resolves_site_mem k x y _ h,
   fun y d h => by
     have := arrive_site_mem k x y (t0 + d.val) (by simpa [Nat.add_assoc] using h)
     simpa [Nat.add_assoc] using this⟩

#print axioms resolveSites
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
