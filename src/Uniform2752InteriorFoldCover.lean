import Alias29ContactsPartition

/-!
# Coverage of an interior failure: the slot facts

InteriorFold plan §3, *Coverage* (`docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md`), with
the vocabulary of Sites §2 and Interior §2.  For tapes `p`, a target path `w` and digit words
`u`, `v`:

* a helper `h` *resolves* slot `t` if it sits at the target's site at `t` and either leaves by the
  other bit or follows with a digit at least the target's (`Resolves`); the slot is *unresolved*
  when no helper resolves it (`Unres`);
* `siteD t` is the other parent of the sibling `Sibling w t`, and `siteO t` the other parent of the
  outer child `outer t = step (Sibling w t) (!(w.dir t))`.

Theorems:

* `unres_of_not_direct` (C1): a slot without a direct contact is unresolved; with `deepAt j` this
  gives the unresolved bit at `j` (`unres_at_first`).
* `pre_slot` (C2): at a slot with a direct or an immediate contact, the slot is resolved, or `D` is
  occupied at `t`, or `O` is occupied at `t+1`; `pre_slots` applies it to every slot before the
  first failure.
* `claim1` (C3, Sites §2 Claim 1): at a valid unresolved slot with `D` and `O` empty, the outer
  child is joined to depth `44-t` from date `t+2` and is unvisited at `t+2`.

These are the pointwise facts behind the factors `D_t + O_{t+1}` before `j` and the cover of the
live outer child after `j`; they hold for any schedule and any count limits.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts
open Finset
noncomputable section
set_option autoImplicit false

namespace Cover

/-- The other parent of `step z d`: `z + 1024 + d` (mod 2049). -/
def otherPar (z : Site) (d : Bool) : Site := ⟨(z.val + 1024 + d.toNat) % 2049, Nat.mod_lt _ (by decide)⟩

/-- The two parents of a child. -/
theorem parents (x z : Site) (c d : Bool) (e : step x c = step z d) :
    (x = z ∧ c = d) ∨ (x = otherPar z d ∧ c = !d) := by
  have f := eqChild x z c d e
  have hx := x.isLt
  have hz := z.isLt
  by_cases h : c = d
  · subst h
    left
    refine ⟨?_, rfl⟩
    have s := Geometry.childInjective f
    unfold Geometry.same at s
    apply Fin.ext
    omega
  · right
    have hc : c = !d := by cases c <;> cases d <;> simp_all
    refine ⟨?_, hc⟩
    subst hc
    have k : (((!d).toNat : ℕ) : ℤ) = 1 - ((d.toNat : ℕ) : ℤ) := by cases d <;> rfl
    rw [k] at f
    have s := (Geometry.otherParent (bitNat d)).mp f
    unfold Geometry.same at s
    have hd := Bool.toNat_le d
    apply Fin.ext
    show x.val = (z.val + 1024 + d.toNat) % 2049
    omega

variable {H : Type} (p : Tapes H) (w : Path) (u : H → ℕ → ℕ) (v : ℕ → ℕ)

/-- Helper `h` resolves slot `t`. -/
def Resolves (t : ℕ) (h : H) : Prop :=
  p.pos h t = w.site t ∧ (p.dir h t ≠ w.dir t ∨ v t ≤ u h t)

/-- Slot `t` is unresolved. -/
def Unres (t : ℕ) : Prop := ¬ ∃ h, Resolves p w u v t h

/-- `D_t`: the other parent of the sibling. -/
def siteD (t : ℕ) : Site := otherPar (w.site t) (!(w.dir t))

/-- The outer child of the sibling. -/
def outer (t : ℕ) : Site := step (Sibling w t) (!(w.dir t))

/-- `O_{t+1}`: the other parent of the outer child. -/
def siteO (t : ℕ) : Site := otherPar (Sibling w t) (!(w.dir t))

/-- A parent of the sibling at date `t` is the target's site or `D_t`. -/
theorem sibling_parent (t : ℕ) (x : Site) (c : Bool) (e : step x c = Sibling w t) :
    (x = w.site t ∧ c = !(w.dir t)) ∨ (x = siteD w t ∧ c = w.dir t) := by
  rcases parents x (w.site t) c (!(w.dir t)) e with h | h
  · exact Or.inl h
  · right; refine ⟨h.1, ?_⟩; rw [h.2, Bool.not_not]

/-- A parent of the outer child is the sibling or `O`. -/
theorem outer_parent (t : ℕ) (x : Site) (c : Bool) (e : step x c = outer w t) :
    x = Sibling w t ∨ x = siteO w t := by
  rcases parents x (Sibling w t) c (!(w.dir t)) e with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- C1: a slot without a direct contact is unresolved. -/
theorem unres_of_not_direct (t : ℕ) (h : ¬ Direct p w u v t) : Unres p w u v t := by
  rintro ⟨g, hp, hr⟩
  apply h
  by_cases e : p.dir g t = w.dir t
  · right
    refine ⟨g, ?_, hr.resolve_left (fun n => n e)⟩
    rw [hp, e]; rfl
  · left
    refine ⟨g, ?_⟩
    rw [p.follows, hp]
    unfold Sibling
    congr 1
    cases a : p.dir g t <;> cases b : w.dir t <;> simp_all

/-- The unresolved bit at the first failure. -/
theorem unres_at_first (j : ℕ) (f : First p w u v j) : Unres p w u v j :=
  unres_of_not_direct p w u v j f.2.1

/-- No helper at the sibling at `t+1` on an unresolved slot with `D_t` empty. -/
theorem sibling_empty (t : ℕ) (un : Unres p w u v t) (nD : ¬ Visited p t (siteD w t)) :
    ¬ Visited p (t+1) (Sibling w t) := by
  rintro ⟨g, hg⟩
  rw [p.follows] at hg
  rcases sibling_parent w t _ _ hg with ⟨a, b⟩ | ⟨a, _⟩
  · exact un ⟨g, a, Or.inl (by rw [b]; cases w.dir t <;> simp)⟩
  · exact nD ⟨g, a⟩

/-- No good send to the sibling on an unresolved slot with `D_t` empty. -/
theorem no_goodSend (t : ℕ) (un : Unres p w u v t) (nD : ¬ Visited p t (siteD w t)) :
    ¬ GoodSend p w u v t := by
  rintro ⟨g, hg, hd⟩
  rcases sibling_parent w t _ _ hg with ⟨a, _⟩ | ⟨a, _⟩
  · exact un ⟨g, a, Or.inr hd⟩
  · exact nD ⟨g, a⟩

/-- C2: a slot with a direct or an immediate contact is resolved, or `D_t` is occupied at `t`,
or `O` at `t+1`. -/
theorem pre_slot (t : ℕ) (h : Direct p w u v t ∨ Immediate p w t) :
    ¬ Unres p w u v t ∨ Visited p t (siteD w t) ∨ Visited p (t+1) (siteO w t) := by
  by_contra bad
  push Not at bad
  obtain ⟨un, nD, nO⟩ := bad
  have nS := sibling_empty p w u v t un nD
  have nG := no_goodSend p w u v t un nD
  rcases h with d | im
  · rcases d with d | d
    · exact nS d
    · exact nG d
  · obtain ⟨g, hg⟩ := im (!(w.dir t))
    have e : ∃ c, step (p.pos g (t+1)) c = outer w t := by
      rcases hg with e | e
      · exact ⟨false, e.symm⟩
      · exact ⟨true, e.symm⟩
    obtain ⟨c, e⟩ := e
    rcases outer_parent w t _ c e with a | a
    · exact nS ⟨g, a⟩
    · exact nO ⟨g, a⟩

/-- C2 at every slot before the first failure. -/
theorem pre_slots (j : ℕ) (f : First p w u v j) (t : ℕ) (ht : t < j) :
    ¬ Unres p w u v t ∨ Visited p t (siteD w t) ∨ Visited p (t+1) (siteO w t) :=
  pre_slot p w u v t (f.2.2.2 t ht)

/-- C3 (Sites §2, Claim 1): at a valid unresolved slot with `D_t` and `O_{t+1}` empty, the outer
child is joined to depth `44-t` from date `t+2` and unvisited at `t+2`. -/
theorem claim1 (t : ℕ) (ht : t < 44) (ok : Valid p w u v t) (un : Unres p w u v t)
    (nD : ¬ Visited p t (siteD w t)) (nO : ¬ Visited p (t+1) (siteO w t)) :
    Joined p (44-t) (t+2) (outer w t) ∧ ¬ Visited p (t+2) (outer w t) := by
  have nS := sibling_empty p w u v t un nD
  have nG := no_goodSend p w u v t un nD
  have hJ := ok.resolve_right nG
  rw [show 45 - t = 44 - t + 1 by omega, Joined] at hJ
  have nV : ¬ Visited p (t+2) (outer w t) := by
    rintro ⟨g, hg⟩
    rw [p.follows] at hg
    rcases outer_parent w t _ _ hg with a | a
    · exact nS ⟨g, a⟩
    · exact nO ⟨g, a⟩
  refine ⟨?_, nV⟩
  rcases hJ (!(w.dir t)) with a | ⟨g, hg⟩
  · exact a
  · exfalso
    rcases outer_parent w t _ _ hg with a | a
    · exact nS ⟨g, a⟩
    · exact nO ⟨g, a⟩

#print axioms parents
#print axioms unres_at_first
#print axioms pre_slots
#print axioms claim1

end Cover
end
end Short2755.Primary.RootGame.Alias29.Contacts

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Contacts.Cover
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold

/-- The slot facts of an interior failure at `j` on the actual tickets: the bit at `j` is
unresolved, every earlier slot is resolved or has `D` or `O` occupied, and at every valid slot
the outer child of an unresolved slot with `D` and `O` empty is joined and unvisited. -/
theorem deep_slots (k : Fin 3) {n : ℕ} (a : Batch.Bucket n) (r : Ticket) {j : ℕ}
    (h : deepAt j k n a r) :
    let p := Event.tapes k a
    let w := Event.path k r
    let u := Event.digits ∘ a
    let v := Event.digits r
    Unres p w u v j ∧
      (∀ t < j, ¬ Unres p w u v t ∨ Visited p t (siteD w t) ∨ Visited p (t+1) (siteO w t)) ∧
      ∀ t < 44, Unres p w u v t → ¬ Visited p t (siteD w t) → ¬ Visited p (t+1) (siteO w t) →
        Joined p (44-t) (t+2) (outer w t) ∧ ¬ Visited p (t+2) (outer w t) :=
  ⟨unres_at_first _ _ _ _ j h.2, pre_slots _ _ _ _ j h.2,
    fun t ht => claim1 _ _ _ _ t ht (h.1.1 t ht)⟩

#print axioms deep_slots

theorem ind_le_one (P : Prop) : Masks.ind P ≤ 1 := by unfold Masks.ind; split_ifs <;> norm_num
theorem ind_nonneg (P : Prop) : 0 ≤ Masks.ind P := by unfold Masks.ind; split_ifs <;> norm_num
theorem ind_or3 (P Q R : Prop) (h : P ∨ Q ∨ R) : 1 ≤ Masks.ind P + Masks.ind Q + Masks.ind R := by
  have hp := ind_nonneg P
  have hq := ind_nonneg Q
  have hr := ind_nonneg R
  rcases h with h | h | h
  · rw [show Masks.ind P = 1 from if_pos h]; linarith
  · rw [show Masks.ind Q = 1 from if_pos h]; linarith
  · rw [show Masks.ind R = 1 from if_pos h]; linarith

/-- The factor of an earlier slot in indicator form: `1 ≤ [resolved] + D_t + O_{t+1}`. -/
theorem pre_ind (k : Fin 3) {n : ℕ} (a : Batch.Bucket n) (r : Ticket) {j : ℕ}
    (h : deepAt j k n a r) (t : ℕ) (ht : t < j) :
    1 ≤ Masks.ind (¬ Unres (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t) +
      Masks.ind (Visited (Event.tapes k a) t (siteD (Event.path k r) t)) +
      Masks.ind (Visited (Event.tapes k a) (t+1) (siteO (Event.path k r) t)) :=
  ind_or3 _ _ _ ((deep_slots k a r h).2.1 t ht)

/-- The factor of a later unresolved slot in indicator form:
`[unresolved] ≤ D_t + O_{t+1} + [outer child live]`. -/
theorem post_ind (k : Fin 3) {n : ℕ} (a : Batch.Bucket n) (r : Ticket) {j : ℕ}
    (h : deepAt j k n a r) (t : ℕ) (ht : t < 44) :
    Masks.ind (Unres (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t) ≤
      Masks.ind (Visited (Event.tapes k a) t (siteD (Event.path k r) t)) +
      Masks.ind (Visited (Event.tapes k a) (t+1) (siteO (Event.path k r) t)) +
      Masks.ind (Joined (Event.tapes k a) (44-t) (t+2) (outer (Event.path k r) t) ∧
        ¬ Visited (Event.tapes k a) (t+2) (outer (Event.path k r) t)) := by
  by_cases u : Unres (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t
  · rw [show Masks.ind (Unres _ _ _ _ t) = 1 from if_pos u]
    apply ind_or3
    by_cases d : Visited (Event.tapes k a) t (siteD (Event.path k r) t)
    · exact Or.inl d
    by_cases o : Visited (Event.tapes k a) (t+1) (siteO (Event.path k r) t)
    · exact Or.inr (Or.inl o)
    exact Or.inr (Or.inr ((deep_slots k a r h).2.2 t ht u d o))
  · rw [show Masks.ind (Unres _ _ _ _ t) = 0 from if_neg u]
    linarith [ind_nonneg (Visited (Event.tapes k a) t (siteD (Event.path k r) t)),
      ind_nonneg (Visited (Event.tapes k a) (t+1) (siteO (Event.path k r) t)),
      ind_nonneg (Joined (Event.tapes k a) (44-t) (t+2) (outer (Event.path k r) t) ∧
        ¬ Visited (Event.tapes k a) (t+2) (outer (Event.path k r) t))]

#print axioms pre_ind
#print axioms post_ind

end InteriorFold
end
end Short2755.Primary.RootGame.Alias29.Reentry
