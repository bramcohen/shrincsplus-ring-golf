import Alias29ContactsRepair
/-!
Minimal covers of the sibling subtree, and their split at a block boundary (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.  Pure combinatorics on `Joined`: no probability.

* `Cover n` : a cut of the depth-`n` binary subtree: each branch is closed by a `Sent` cell (`none`) or continues (`some`); at depth `0` the node is a `Visited` cell.  `numCovers n = (1 + numCovers (n-1))^2` (Catalan-like).
* `Cover.cells` : the cells (date, site, kind) a cover requires.
* `cover_le` : `Joined p n t x` implies some cover has every cell witnessed.
* `split_joined` : at a date `T` with `t <= T <= t + n`, `Joined p n t x` splits into witnessed `Sent` cells dated before `T` and frontier nodes at date `T`, each `Joined` for the remaining depth.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section

variable {H : Type} (p : Tapes H)

inductive Cell
  | vis (t : ℕ) (x : Site)
  | sent (t : ℕ) (x : Site)

def Cell.date : Cell → ℕ
  | .vis t _ => t
  | .sent t _ => t

def Cell.holds : Cell → Prop
  | .vis t x => Visited p t x
  | .sent t x => Sent p t x

def Cover : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool → Option (Cover n)

def Cover.cells : (n : ℕ) → Cover n → ℕ → Site → List Cell
  | 0, _, t, x => [Cell.vis t x]
  | n + 1, c, t, x =>
    (match c false with
      | none => [Cell.sent t (step x false)]
      | some c' => Cover.cells n c' (t + 1) (step x false)) ++
    (match c true with
      | none => [Cell.sent t (step x true)]
      | some c' => Cover.cells n c' (t + 1) (step x true))

/-- The number of covers of the depth-`n` subtree. -/
def numCovers : ℕ → ℕ
  | 0 => 1
  | n + 1 => (1 + numCovers n) ^ 2

theorem cover_le {n t : ℕ} {x : Site} (h : Joined p n t x) :
    ∃ c : Cover n, ∀ cell ∈ Cover.cells n c t x, cell.holds p := by
  induction n generalizing t x with
  | zero =>
    refine ⟨(), ?_⟩
    intro cell hcell
    simp only [Cover.cells, List.mem_singleton] at hcell
    subst hcell
    exact h
  | succ n ih =>
    rw [Joined] at h
    have key : ∀ b : Bool, ∃ o : Option (Cover n),
        (match o with
          | none => Sent p t (step x b)
          | some c' => ∀ cell ∈ Cover.cells n c' (t + 1) (step x b), cell.holds p) := by
      intro b
      rcases h b with j | s
      · obtain ⟨c', hc'⟩ := ih j
        exact ⟨some c', hc'⟩
      · exact ⟨none, s⟩
    choose c hc using key
    refine ⟨c, ?_⟩
    intro cell hcell
    simp only [Cover.cells, List.mem_append] at hcell
    rcases hcell with hm | hm
    · have hf := hc false
      generalize c false = o at hm hf
      cases o with
      | none =>
        simp only [List.mem_singleton] at hm
        subst hm
        exact hf
      | some c' => exact hf cell hm
    · have hf := hc true
      generalize c true = o at hm hf
      cases o with
      | none =>
        simp only [List.mem_singleton] at hm
        subst hm
        exact hf
      | some c' => exact hf cell hm

/-- The split at a date `T`: witnessed `Sent` cells dated before `T`, and frontier nodes at `T`. -/
theorem split_joined (T : ℕ) : ∀ (n t : ℕ) (x : Site), Joined p n t x → t ≤ T → T ≤ t + n →
    ∃ (cs : List Cell) (fr : List Site),
      (∀ c ∈ cs, c.holds p ∧ c.date < T) ∧ (∀ s ∈ fr, Joined p (t + n - T) T s) := by
  intro n
  induction n with
  | zero =>
    intro t x h h1 h2
    have e : t = T := by omega
    subst e
    exact ⟨[], [x], by simp, by simpa using h⟩
  | succ n ih =>
    intro t x h h1 h2
    by_cases e : t = T
    · subst e
      exact ⟨[], [x], by simp, by simpa using h⟩
    · rw [Joined] at h
      have key : ∀ b : Bool, ∃ (cs : List Cell) (fr : List Site),
          (∀ c ∈ cs, c.holds p ∧ c.date < T) ∧ (∀ s ∈ fr, Joined p (t + (n + 1) - T) T s) := by
        intro b
        rcases h b with j | s
        · obtain ⟨cs, fr, hcs, hfr⟩ := ih (t + 1) (step x b) j (by omega) (by omega)
          refine ⟨cs, fr, hcs, fun s hs => ?_⟩
          have := hfr s hs
          rwa [show t + 1 + n - T = t + (n + 1) - T by omega] at this
        · refine ⟨[Cell.sent t (step x b)], [], ?_, by simp⟩
          intro c hc
          simp only [List.mem_singleton] at hc
          subst hc
          exact ⟨s, by simp [Cell.date]; omega⟩
      obtain ⟨cs0, fr0, h0, g0⟩ := key false
      obtain ⟨cs1, fr1, h1', g1⟩ := key true
      refine ⟨cs0 ++ cs1, fr0 ++ fr1, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact h0 c hc
        · exact h1' c hc
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact g0 s hs
        · exact g1 s hs

#print axioms cover_le
#print axioms split_joined
end
end Short2755.Primary.RootGame.Alias29.Contacts
