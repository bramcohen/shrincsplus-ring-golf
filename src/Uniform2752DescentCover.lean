import Alias29ExternalEvent

/-! From closure locations to the digest event (PlayerDescent2752.md, the section From the
locations to the exact Lean event).

* `InC D lc A j i e`: the helper closure C(H) at row `j`, site `i`, degree `e`.  A helper mate
  `(j, step (pos h j) (!dir h j))` at degree at most `D h j`; a helper leaf `(45, pos h 46)` at
  degree at most `lc h`; and `(j, i)` at degree at most `A j` when both child zeros of row `j+1`
  are present.
* `supply`: a member is a helper mate of at least its degree, or `Joined` at depth `45-j`, time
  `j+1`, or (row 45) a helper leaf of at least its degree.  This is the descending row induction.
* `valid_of_mem`, `guard_of_mem`: memberships of the target's mates, opposite mid, terminal
  sibling and terminal leaf give `Valid` and `Guard`.
* `covered_of_mem`: the same for `Event.covered`, with the helper degrees given by the digits and
  the last word.
-/

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Contacts.Cover
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Contacts

variable {H : Type} (p : Tapes H)

/-- The helper closure. -/
inductive InC (D : H → ℕ → ℕ) (lc : H → ℕ) (A : ℕ → ℕ) : ℕ → Site → ℕ → Prop
  | mate (h : H) (j e : ℕ) : j ≤ 45 → e ≤ D h j → InC D lc A j (step (p.pos h j) (!(p.dir h j))) e
  | leaf (h : H) (e : ℕ) : e ≤ lc h → InC D lc A 45 (p.pos h 46) e
  | join (j : ℕ) (i : Site) (e : ℕ) : j < 45 → e ≤ A j →
      InC D lc A (j+1) (step i false) 0 → InC D lc A (j+1) (step i true) 0 → InC D lc A j i e

variable {p} {D : H → ℕ → ℕ} {lc : H → ℕ} {A : ℕ → ℕ}

theorem supply {j : ℕ} {i : Site} {e : ℕ} (m : InC p D lc A j i e) :
    (∃ h, step (p.pos h j) (!(p.dir h j)) = i ∧ e ≤ D h j) ∨
      (j ≤ 44 ∧ Joined p (45 - j) (j+1) i) ∨
      (j = 45 ∧ ∃ h, p.pos h 46 = i ∧ e ≤ lc h) := by
  induction m with
  | mate h j e _ le => exact .inl ⟨h, rfl, le⟩
  | leaf h e le => exact .inr (.inr ⟨rfl, h, rfl, le⟩)
  | join j i e hj _ _ _ ih0 ih1 =>
    refine .inr (.inl ⟨by omega, ?_⟩)
    rw [show 45 - j = (44 - j) + 1 by omega, Joined]
    have side : ∀ b : Bool,
        ((∃ h, step (p.pos h (j+1)) (!(p.dir h (j+1))) = step i b ∧ 0 ≤ D h (j+1)) ∨
          (j + 1 ≤ 44 ∧ Joined p (45 - (j+1)) (j+1+1) (step i b)) ∨
          (j + 1 = 45 ∧ ∃ h, p.pos h 46 = step i b ∧ 0 ≤ lc h)) →
        Joined p (44 - j) (j+1+1) (step i b) ∨ Sent p (j+1) (step i b) := by
      intro b r
      rcases r with ⟨h, e, -⟩ | ⟨-, jn⟩ | ⟨e45, h, e, -⟩
      · exact .inr ⟨h, e⟩
      · rw [show 45 - (j+1) = 44 - j by omega] at jn
        exact .inl jn
      · left
        rw [show 44 - j = 0 by omega, Joined]
        exact ⟨h, by rw [show j + 1 + 1 = 46 by omega]; exact e⟩
    intro b
    cases b
    · exact side false ih0
    · exact side true ih1

/-- Ordinary mates. -/
theorem valid_of_mem (w : Path) (u : H → ℕ → ℕ) (v : ℕ → ℕ) {j : ℕ} (hj : j < 44)
    (hD : ∀ h, D h j = u h j) (m : InC p D lc A j (Sibling w j) (v j)) : Valid p w u v j := by
  rcases supply m with ⟨h, e, le⟩ | ⟨-, jn⟩ | ⟨e45, -⟩
  · exact .inr ⟨h, e, (hD h) ▸ le⟩
  · exact .inl jn
  · omega

theorem helper_mid (h : H) (g : GuardWord) : (endAt (helper p h) g).mid = p.pos h 45 :=
  (p.follows h 44).symm

theorem helper_leaf (h : H) (g : GuardWord) : (endAt (helper p h) g).leaf = p.pos h 46 := by
  show step (endAt (helper p h) g).mid (p.dir h 45) = _
  rw [helper_mid]
  exact (p.follows h 45).symm

theorem helper_sib (h : H) (g : GuardWord) :
    (endAt (helper p h) g).sib = step (p.pos h 45) (!(p.dir h 45)) := by
  show step (endAt (helper p h) g).mid (!(p.dir h 45)) = _
  rw [helper_mid]

theorem pair_of_pos (h : H) (g : GuardWord) (y : Site)
    (r : p.pos h 46 = y ∨ step (p.pos h 45) (!(p.dir h 45)) = y) :
    Pair (endAt (helper p h) g).mid y := by
  rw [helper_mid]
  unfold Pair
  rw [p.follows h 45] at r
  cases d : p.dir h 45 <;> rw [d] at r <;> rcases r with r | r <;> rw [← r] <;> simp

/-- The terminal guard. -/
theorem guard_of_mem (g : H → GuardWord) (w : Path) (gx : GuardWord)
    (h44 : ∀ h, D h 44 = (g h).a) (h45 : ∀ h, D h 45 = (g h).b) (hl : ∀ h, lc h = 13 + (g h).c)
    (mo : InC p D lc A 44 (endAt w gx).opp gx.a)
    (ms : InC p D lc A 45 (endAt w gx).sib gx.b)
    (mt : InC p D lc A 45 (endAt w gx).leaf (13 + gx.c)) :
    Guard (fun h => endAt (helper p h) (g h)) (endAt w gx) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases supply ms with ⟨h, e, le⟩ | ⟨c, -⟩ | ⟨-, h, e, -⟩
    · refine ⟨h, .inr ⟨?_, ?_⟩⟩
      · rw [helper_sib]; exact e
      · show gx.b ≤ (g h).b
        rw [← h45]; exact le
    · omega
    · exact ⟨h, .inl (by rw [helper_leaf]; exact e)⟩
  · rcases supply mt with ⟨h, e, le⟩ | ⟨c, -⟩ | ⟨-, h, e, le⟩
    · refine ⟨h, .inr ⟨?_, ?_, ?_⟩⟩
      · rw [helper_sib]; exact e
      · have := (g h).second
        rw [h45] at le
        show (g h).b = 13
        omega
      · have := (g h).second
        rw [h45] at le
        show gx.c = 0
        omega
    · omega
    · refine ⟨h, .inl ⟨?_, ?_⟩⟩
      · rw [helper_leaf]; exact e
      · rw [hl] at le
        show gx.c ≤ (g h).c
        omega
  · rcases supply mo with ⟨h, e, le⟩ | ⟨-, jn⟩ | ⟨c, -⟩
    · exact .inl ⟨h, .inr ⟨e, by show gx.a ≤ (g h).a; rw [← h44]; exact le⟩⟩
    · right
      intro b
      rw [show 45 - 44 = 0 + 1 from rfl, Joined] at jn
      rcases jn b with vis | ⟨h, e⟩
      · rw [Joined] at vis
        obtain ⟨h, e⟩ := vis
        exact ⟨h, pair_of_pos h (g h) _ (.inl e)⟩
      · exact ⟨h, pair_of_pos h (g h) _ (.inr e)⟩
    · omega

end Short2755.Primary.RootGame.Alias29.Contacts.Cover

namespace Short2755.Primary.RootGame.Alias29.Event
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Cover
open _root_.Alias29.Digest (Ticket)

variable {H : Type} (k : Fin 3) (a : H → Ticket) (x : Ticket)

/-- The helper degrees of PlayerDescent: digits below row 44, then the last word. -/
noncomputable def mateDeg (h : H) (j : ℕ) : ℕ :=
  if j < 44 then digits (a h) j else if j = 44 then (last (a h)).a else (last (a h)).b

noncomputable def leafDeg (h : H) : ℕ := 13 + (last (a h)).c

/-- The closure of the helpers' locations, with caps `A`. -/
abbrev Mem (A : ℕ → ℕ) := InC (tapes k a) (mateDeg a) (leafDeg a) A

theorem covered_of_mem (A : ℕ → ℕ)
    (hv : ∀ j < 44, ¬ (j = 0 ∧ digits x 0 = 0) →
      Mem k a A j (Sibling (path k x) j) (digits x j))
    (mo : Mem k a A 44 (terminal k x).opp (last x).a)
    (ms : Mem k a A 45 (terminal k x).sib (last x).b)
    (mt : Mem k a A 45 (terminal k x).leaf (13 + (last x).c)) :
    covered k a x := by
  refine ⟨fun j hj => ?_, ?_⟩
  · by_cases z : j = 0 ∧ digits x 0 = 0
    · exact .inr z
    · left
      exact valid_of_mem (p := tapes k a) (path k x) (digits ∘ a) (digits x) hj
        (fun h => by unfold mateDeg; rw [if_pos hj]; rfl) (hv j hj z)
  · show Guard (fun h => endAt (helper (tapes k a) h) (last (a h))) (endAt (path k x) (last x))
    exact guard_of_mem (p := tapes k a) (fun h => last (a h)) (path k x) (last x)
        (fun h => by unfold mateDeg; rw [if_neg (by omega), if_pos rfl])
        (fun h => by unfold mateDeg; rw [if_neg (by omega), if_neg (by omega)])
        (fun h => rfl) mo ms mt

#print axioms covered_of_mem
end Short2755.Primary.RootGame.Alias29.Event
