import Uniform2752InteriorBandOrder

/-! Contacts at an ordinary site cannot use a label that was centered
within the previous ten turns. For a late first marker use the survivors
of the first four turns. Both deductions include earlier marker labels. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
set_option autoImplicit false

variable {Λ : Type} {tape : Tape Λ} {target : ℕ → Fin 2049}
  {a s : ℕ} {z : Fin 2049} {l : Λ}

/-- In the frame at the first differing turn the exit is at -1 or 0
and the requested site lies in the alternate band. -/
def ExitFrame (tape : Tape Λ) (l : Λ) (t s : ℕ)
    (z : Fin 2049) : Prop :=
  ∃ (left : Bool) (origin : ℤ) (x : ℤ), -1 ≤ x ∧ x ≤ 0 ∧
    same x (orient left origin (tape.pos l (t+1)).val 0) ∧
    alt 0 512 (orient left origin z.val (s-(t+1)))

def Ordinary (tape : Tape Λ) (target : ℕ → Fin 2049) (s : ℕ) (z : Fin 2049) : Prop :=
  target s ≠ z ∧ ∀ l t, t < s → s ≤ t+10 → tape.pos l t = target t →
    tape.pos l (t+1) ≠ target (t+1) → ExitFrame tape l t s z

theorem Ordinary.excludes {a : ℕ} (site : Ordinary tape target s z)
    (start : tape.pos l a = target a) (lo : a ≤ s) (hi : s ≤ a + 10) : tape.pos l s ≠ z := by
  by_cases eq : a = s
  · subst s
    exact fun hit => site.1 (start.symm.trans hit)
  by_cases follow : tape.pos l (a+1) = target (a+1)
  · exact site.excludes (a := a+1) follow (by omega) (by omega)
  intro hit
  obtain ⟨left,origin,x,xl,xh,src,dst⟩ := site.2 l a (by omega) hi start follow
  have path := orientReach left origin 0
    (tapeReach (tape.pos l) (tape.dir l) (tape.follows l) (a+1) (s-(a+1)))
  rw [show a + 1 + (s-(a+1)) = s by omega, hit, Nat.zero_add] at path
  exact no_exit (by omega) ⟨xl,xh⟩ dst (reach_same path src.symm)
termination_by s-a
decreasing_by omega


def centered (tape : Tape Λ) (target : ℕ → Fin 2049) (a : ℕ) (C : Finset Λ) : Prop :=
  ∀ l ∈ C, tape.pos l a = target a

/-- A survivor stays through date a+4 and therefore excludes all
first sites through a+12, including the earlier ones. -/
theorem survivor_excludes (site : Ordinary tape target s z)
    (survives : ∀ t, a ≤ t → t ≤ a+4 → tape.pos l t = target t)
    (lo : a ≤ s) (hi : s ≤ a+12) : tape.pos l s ≠ z :=
  site.excludes (survives (min s (a+4)) (by omega) (by omega)) (by omega) (by omega)

variable [DecidableEq Λ]

def firstExcluded (a s : ℕ) (C exits earlier : Finset Λ) :=
  (if s ≤ a+10 then C else C \ exits) ∪ earlier

/-- The same exclusion argument applies to the earlier markers, so
their labels are disjoint from all the centers being charged here. -/
theorem first_exclusion {C exits earlier : Finset Λ} {e : ℕ}
    (center : centered tape target a C) (cap : exits.card ≤ e)
    (stays : ∀ l ∈ C \ exits, ∀ t, a ≤ t → t ≤ a+4 → tape.pos l t = target t)
    (past : ∀ l ∈ earlier, ∃ t, a ≤ t ∧ t ≤ s ∧ Ordinary tape target t (tape.pos l t))
    (site : Ordinary tape target s z) (lo : a ≤ s) (hi : s ≤ a+12)
    (fresh : ∀ l ∈ earlier, tape.pos l s ≠ z) :
    (if s ≤ a+10 then C.card else C.card - e) + earlier.card ≤
      (firstExcluded a s C exits earlier).card ∧
    ∀ l ∈ firstExcluded a s C exits earlier, tape.pos l s ≠ z := by
  let U := if s ≤ a+10 then C else C \ exits
  have avoid : ∀ l ∈ U, ∀ t, a ≤ t → t ≤ s → ∀ w, Ordinary tape target t w →
      tape.pos l t ≠ w := by
    intro i mem t lt ts w ord
    unfold U at mem
    split at mem
    · exact ord.excludes (center i mem) lt (by omega)
    · exact survivor_excludes ord (stays i mem) lt (by omega)
  have dis : Disjoint U earlier := by
    refine disjoint_left.mpr fun l hl he => ?_
    obtain ⟨t,lt,ts,ord⟩ := past l he
    exact avoid l hl t lt ts _ ord rfl
  constructor
  · change _ ≤ (U ∪ earlier).card
    rw [card_union_of_disjoint dis]
    apply Nat.add_le_add_right
    unfold U
    split
    · exact le_rfl
    · exact (Nat.sub_le_sub_left cap _).trans (le_card_sdiff _ _)
  · intro i mem
    exact (mem_union.mp mem).elim (fun hu => avoid i hu s lo le_rfl z site) (fresh i)

omit [DecidableEq Λ] in
/-- End labels either already occupy a center at the request or
are named by an arrival that the moved request crosses. -/
theorem ending_exclusion {ending : Finset Λ} {x : Record Λ}
    (atDate : x.date = s) (atSite : tape.pos x.label s = z)
    (site : Ordinary tape target s z)
    (named : ∀ i ∈ ending,
      (∃ t, t ≤ s ∧ s ≤ t+10 ∧ tape.pos i t = target t) ∨
      (∃ y : Record Λ, y.label = i ∧ s ≤ y.date ∧ y.date ≤ s+3 ∧
        (s = y.date → x.label ≠ i) ∧ (s < y.date → Framed tape x y))) :
    x.label ∉ ending := by
  intro mem
  rcases named x.label mem with ⟨_,lt,hi,eq⟩|⟨y,lab,lo,hi,tie,frame⟩
  · exact site.excludes eq lt hi atSite
  · have early : s < y.date := lt_of_le_of_ne lo (fun eq => tie eq rfl)
    exact (frame early).distinct (by omega) (by omega) lab.symm

/-- The fixed early/late envelope before summing over markers. -/
def firstPrice (early late : ℚ) (c e : ℕ) : ℚ :=
  max 0 (max (early - c) (late - (↑(c-e) : ℚ)))

theorem first_price {P early late : ℚ} {c e n : ℕ}
    (h : P ≤ if s ≤ a+10 then early else late) :
    max (P - (↑((if s ≤ a+10 then c else c-e) + n) : ℚ)) 0 ≤
      max (firstPrice early late c e - n) 0 := by
  have e0 : early - c ≤ firstPrice early late c e :=
    (le_max_left _ _).trans (le_max_right _ _)
  have e1 : late - (↑(c-e) : ℚ) ≤ firstPrice early late c e :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine max_le_max ?_ le_rfl
  split_ifs at h ⊢ <;> rw [Nat.cast_add] <;> linarith

#print axioms ending_exclusion
#print axioms first_price
#print axioms Ordinary.excludes
#print axioms first_exclusion
end Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
