import Uniform2752DescentCover
import Uniform2754FinalPEvent

/-! The descent along the selected ticket (PlayerDescent2752.md, Descent and the two top degrees of
the last row), from named local steps, and the bridge to `Scan2754P.event`.

On the target path `w`, the active site at row `j` is `w.site (j+1)` and the mate is
`Sibling w j`.  `Id j i e` says the output at `(j, i, e)` is identified as genuine.  `Mem` is any
location predicate, in the application the helper closure.  The local steps are hypotheses:
* `mateStep`: on a mate run with literal cut `Dt j`, an identified output below the cut gives
  the identified operand one degree up, with its location in `Mem`;
* `actStep`: the same on the active run, with cut `At j` (the row cap, `13 + c` at row 45);
* `pairStep`: an identified active output at the cap of a row below 45 gives both degree-zero
  children of row `j+1`, identified and in `Mem`.
* `start`: the two row-zero endpoints are identified.

* `unary_run`: the unary induction from degree zero to the cut.
* `descent_rows`: every mate location `(j, Sibling w j, Dt j)` is in `Mem`, except at row zero
  with `Dt 0 = 0`, and the row-45 active location at its cut is in `Mem`.
* `Event.covered_of_steps`: with `Mem` the helper closure, the steps give `Event.covered`.
* `Scan2754P.event_of_covered`: `Event.covered` at the gathered helpers is the digest event.

The four LocalStep cases of PlayerDescent (owner tree, half or quarter, quarter pair, rows
2..45) are the instances of `mateStep`, `actStep`, `pairStep` and `start` left to the driver.
-/

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Contacts.Cover
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Contacts

theorem unary_run (Mem Id : ℕ → Site → ℕ → Prop) (j : ℕ) (i : Site) (l : ℕ)
    (st : ∀ e < l, Id j i e → Id j i (e+1) ∧ Mem j i (e+1)) (h0 : Id j i 0) :
    ∀ e ≤ l, Id j i e ∧ (e = 0 ∨ Mem j i e) := by
  intro e he
  induction e with
  | zero => exact ⟨h0, .inl rfl⟩
  | succ e ih =>
    obtain ⟨ie, -⟩ := ih (by omega)
    obtain ⟨a, b⟩ := st e (by omega) ie
    exact ⟨a, .inr b⟩

theorem unary_top (Mem Id : ℕ → Site → ℕ → Prop) (j : ℕ) (i : Site) (l : ℕ)
    (st : ∀ e < l, Id j i e → Id j i (e+1) ∧ Mem j i (e+1)) (h0 : Id j i 0)
    (m0 : l = 0 → Mem j i 0) : Id j i l ∧ Mem j i l := by
  obtain ⟨a, b⟩ := unary_run Mem Id j i l st h0 l le_rfl
  refine ⟨a, ?_⟩
  rcases b with b | b
  · subst b; exact m0 rfl
  · exact b

variable (w : Path) (Mem Id : ℕ → Site → ℕ → Prop) (Dt At : ℕ → ℕ)
  (mateStep : ∀ j ≤ 45, ∀ e < Dt j, Id j (Sibling w j) e →
    Id j (Sibling w j) (e+1) ∧ Mem j (Sibling w j) (e+1))
  (actStep : ∀ j ≤ 45, ∀ e < At j, Id j (w.site (j+1)) e →
    Id j (w.site (j+1)) (e+1) ∧ Mem j (w.site (j+1)) (e+1))
  (pairStep : ∀ j < 45, Id j (w.site (j+1)) (At j) →
    ∀ b, Id (j+1) (step (w.site (j+1)) b) 0 ∧ Mem (j+1) (step (w.site (j+1)) b) 0)
  (start : Id 0 (w.site 1) 0 ∧ Id 0 (Sibling w 0) 0)

include mateStep actStep pairStep start

omit mateStep in
/-- The row invariant: both degree-zero locations are identified, and in `Mem` from row one. -/
theorem rows_inv : ∀ j ≤ 45, Id j (w.site (j+1)) 0 ∧ Id j (Sibling w j) 0 ∧
    (1 ≤ j → Mem j (w.site (j+1)) 0 ∧ Mem j (Sibling w j) 0) := by
  intro j hj
  induction j with
  | zero => exact ⟨start.1, start.2, fun h => absurd h (by omega)⟩
  | succ j ih =>
    obtain ⟨a0, -, -⟩ := ih (by omega)
    have top := (unary_run Mem Id j (w.site (j+1)) (At j) (actStep j (by omega)) a0 (At j)
      le_rfl).1
    have ch := pairStep j (by omega) top
    have eu : w.site (j+1+1) = step (w.site (j+1)) (w.dir (j+1)) := w.follows (j+1)
    have ev : Sibling w (j+1) = step (w.site (j+1)) (!(w.dir (j+1))) := rfl
    rw [eu, ev]
    exact ⟨(ch _).1, (ch _).1, fun _ => ⟨(ch _).2, (ch _).2⟩⟩

theorem descent_mates (j : ℕ) (hj : j ≤ 45) (nz : ¬ (j = 0 ∧ Dt 0 = 0)) :
    Mem j (Sibling w j) (Dt j) := by
  obtain ⟨-, v0, mv⟩ := rows_inv w Mem Id At actStep pairStep start j hj
  refine (unary_top Mem Id j (Sibling w j) (Dt j) (mateStep j hj) v0 (fun e => ?_)).2
  rcases Nat.eq_zero_or_pos j with z | z
  · subst z; exact absurd ⟨rfl, e⟩ nz
  · exact (mv z).2

omit mateStep in
theorem descent_leaf (pos : 0 < At 45) : Mem 45 (w.site 46) (At 45) := by
  obtain ⟨a0, -, -⟩ := rows_inv w Mem Id At actStep pairStep start 45 le_rfl
  exact (unary_top Mem Id 45 (w.site (45+1)) (At 45) (actStep 45 le_rfl) a0
    (fun e => absurd e (by omega))).2

end Short2755.Primary.RootGame.Alias29.Contacts.Cover

namespace Short2755.Primary.RootGame.Alias29.Event
open _root_.Short2755.Primary.RootGame.Alias29
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Cover
open _root_.Alias29.Digest (Ticket)

variable {H : Type} (k : Fin 3) (a : H → Ticket) (x : Ticket)

/-- The target's literal cuts: digits below row 44, then the last word. -/
noncomputable def cutDeg (j : ℕ) : ℕ :=
  if j < 44 then digits x j else if j = 44 then (last x).a else (last x).b

theorem covered_of_steps (A : ℕ → ℕ) (At : ℕ → ℕ) (Id : ℕ → Site → ℕ → Prop)
    (hAt : At 45 = 13 + (last x).c)
    (mateStep : ∀ j ≤ 45, ∀ e < cutDeg x j, Id j (Sibling (path k x) j) e →
      Id j (Sibling (path k x) j) (e+1) ∧ Mem k a A j (Sibling (path k x) j) (e+1))
    (actStep : ∀ j ≤ 45, ∀ e < At j, Id j ((path k x).site (j+1)) e →
      Id j ((path k x).site (j+1)) (e+1) ∧ Mem k a A j ((path k x).site (j+1)) (e+1))
    (pairStep : ∀ j < 45, Id j ((path k x).site (j+1)) (At j) →
      ∀ b, Id (j+1) (step ((path k x).site (j+1)) b) 0 ∧
        Mem k a A (j+1) (step ((path k x).site (j+1)) b) 0)
    (start : Id 0 ((path k x).site 1) 0 ∧ Id 0 (Sibling (path k x) 0) 0) :
    covered k a x := by
  have dm := descent_mates (path k x) (Mem k a A) Id (cutDeg x) At mateStep actStep pairStep start
  have c0 : ∀ j, j < 44 → cutDeg x j = digits x j := fun j hj => by unfold cutDeg; rw [if_pos hj]
  apply covered_of_mem k a x A
  · intro j hj z
    have m := dm j (by omega) (by rw [c0 0 (by omega)]; exact z)
    rwa [c0 j hj] at m
  · have m := dm 44 (by omega) (by omega)
    unfold cutDeg at m
    rw [if_neg (by omega), if_pos rfl] at m
    exact m
  · have m := dm 45 le_rfl (by omega)
    unfold cutDeg at m
    rw [if_neg (by omega), if_neg (by omega)] at m
    have e : (terminal k x).sib = Sibling (path k x) 45 := by
      show step (step ((path k x).site 44) ((path k x).dir 44)) (!((path k x).dir 45)) = _
      rw [← (path k x).follows 44]
      rfl
    rw [e]; exact m
  · have m := descent_leaf (path k x) (Mem k a A) Id At actStep pairStep
      start (by omega)
    have e : (terminal k x).leaf = (path k x).site 46 := by
      show step (step ((path k x).site 44) ((path k x).dir 44)) ((path k x).dir 45) = _
      rw [← (path k x).follows 44, ← (path k x).follows 45]
    rw [e, ← hAt]; exact m

#print axioms covered_of_steps
end Short2755.Primary.RootGame.Alias29.Event

namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
open _root_.Alias29.U2754.Digest (Answer Ticket Place)

/-- `Event.covered` at the gathered helpers of the read place is the digest event. -/
theorem event_of_covered (P : _root_.Alias29.U2754.DigestP.Point) (xs : List Answer) (y : Answer)
    (c : Short2755.Primary.RootGame.Alias29.Event.covered
      (Census.tier (Draw2754P.read P y).1)
      (fun i : ↥(gathered P xs (Draw2754P.read P y).1) => i.val) (Draw2754P.read P y).2) :
    event P xs y := c

#print axioms event_of_covered
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P
