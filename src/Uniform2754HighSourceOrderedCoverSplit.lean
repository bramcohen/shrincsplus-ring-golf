import Uniform2754HighSourceOrderedCoverLe
import Uniform2754HighSourceOrderedEventKernel
/-!
The boundary split in count form (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `BCover k` : the in-block part of a cover, `k = T - t` levels: `BCover 0 = Unit` (an open node at the boundary), `BCover (k+1) = Bool -> Option (BCover k)` (`none` = the branch is closed by a `Sent` cell dated `t`).  Fintype.
* `BCover.cells c t x` : the `Sent` cells (all dated before `T`); `BCover.front c t x` : the frontier sites at date `T`; `openCount`, `cellCount` their lengths.
* `split_cover` : `Joined p n t x` with `t + k = T <= t + n` gives a block cover whose cells are all witnessed and whose frontier nodes are all `Joined p (n - k) T s`.
* `bw`, `bsum`, `sum_bw` : the weight of a block cover (each closed branch at date `t` weighs `s t`, each open node weighs `z`) and the identity `sum_c bw c = bsum` with `bsum 0 = z`, `bsum (k+1) = (s t + bsum k (t+1))^2`: the generating function of the replay (`Uniform2754OrderedCoverGFReplay.py`, `block_gf`).
* `prob_le_sum` : the union bound over a finite family of covers.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section

variable {H : Type} (p : Tapes H)

def BCover : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool → Option (BCover n)

instance bcoverFintype : ∀ k, Fintype (BCover k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => by
    haveI := bcoverFintype k
    exact inferInstanceAs (Fintype (Bool → Option (BCover k)))

def BCover.cells : (k : ℕ) → BCover k → ℕ → Site → List Cell
  | 0, _, _, _ => []
  | k + 1, c, t, x =>
    (match c false with
      | none => [Cell.sent t (step x false)]
      | some c' => BCover.cells k c' (t + 1) (step x false)) ++
    (match c true with
      | none => [Cell.sent t (step x true)]
      | some c' => BCover.cells k c' (t + 1) (step x true))

def BCover.front : (k : ℕ) → BCover k → ℕ → Site → List Site
  | 0, _, _, x => [x]
  | k + 1, c, t, x =>
    (match c false with
      | none => []
      | some c' => BCover.front k c' (t + 1) (step x false)) ++
    (match c true with
      | none => []
      | some c' => BCover.front k c' (t + 1) (step x true))

theorem split_cover {n t k : ℕ} {x : Site} (h : Joined p n t x) (hk : k ≤ n) :
    ∃ c : BCover k, (∀ cell ∈ BCover.cells k c t x, cell.holds p ∧ cell.date < t + k) ∧
      ∀ s ∈ BCover.front k c t x, Joined p (n - k) (t + k) s := by
  induction k generalizing n t x with
  | zero =>
    exact ⟨(), by simp [BCover.cells], by
      intro s hs
      simp only [BCover.front, List.mem_singleton] at hs
      subst hs
      simpa using h⟩
  | succ k ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Joined] at h
    have key : ∀ b : Bool, ∃ o : Option (BCover k),
        (match o with
          | none => Sent p t (step x b)
          | some c' => (∀ cell ∈ BCover.cells k c' (t + 1) (step x b), cell.holds p ∧ cell.date < t + 1 + k) ∧
              ∀ s ∈ BCover.front k c' (t + 1) (step x b), Joined p (n' - k) (t + 1 + k) s) := by
      intro b
      rcases h b with j | s
      · obtain ⟨c', hc'⟩ := ih j (by omega)
        exact ⟨some c', hc'⟩
      · exact ⟨none, s⟩
    choose c hc using key
    refine ⟨c, ?_, ?_⟩
    · intro cell hcell
      simp only [BCover.cells, List.mem_append] at hcell
      rcases hcell with hm | hm
      · have hf := hc false
        generalize c false = o at hm hf
        cases o with
        | none =>
          simp only [List.mem_singleton] at hm
          subst hm
          exact ⟨hf, by simp [Cell.date]⟩
        | some c' =>
          obtain ⟨a, _⟩ := hf
          have := a cell hm
          exact ⟨this.1, by have := this.2; omega⟩
      · have hf := hc true
        generalize c true = o at hm hf
        cases o with
        | none =>
          simp only [List.mem_singleton] at hm
          subst hm
          exact ⟨hf, by simp [Cell.date]⟩
        | some c' =>
          obtain ⟨a, _⟩ := hf
          have := a cell hm
          exact ⟨this.1, by have := this.2; omega⟩
    · intro s hs
      simp only [BCover.front, List.mem_append] at hs
      have e : n' + 1 - (k + 1) = n' - k := by omega
      have e2 : t + (k + 1) = t + 1 + k := by omega
      rw [e, e2]
      rcases hs with hm | hm
      · have hf := hc false
        generalize c false = o at hm hf
        cases o with
        | none => simp at hm
        | some c' => exact hf.2 s hm
      · have hf := hc true
        generalize c true = o at hm hf
        cases o with
        | none => simp at hm
        | some c' => exact hf.2 s hm

/-- The weight of a block cover: a closed branch at date `t` weighs `s t`, an open node weighs `z`. -/
def bw (s : ℕ → ℚ) (z : ℚ) : (k : ℕ) → BCover k → ℕ → ℚ
  | 0, _, _ => z
  | k + 1, c, t =>
    (match c false with | none => s t | some c' => bw s z k c' (t + 1)) *
    (match c true with | none => s t | some c' => bw s z k c' (t + 1))

def bsum (s : ℕ → ℚ) (z : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => z
  | k + 1, t => (s t + bsum s z k (t + 1)) ^ 2

theorem sum_bw (s : ℕ → ℚ) (z : ℚ) : ∀ (k t : ℕ), ∑ c : BCover k, bw s z k c t = bsum s z k t := by
  intro k
  induction k with
  | zero =>
    intro t
    change ∑ c : Unit, bw s z 0 c t = _
    simp [bw, bsum]
  | succ k ih =>
    intro t
    have e : ∀ c : BCover (k + 1), bw s z (k + 1) c t =
        ∏ b : Bool, (match c b with | none => s t | some c' => bw s z k c' (t + 1)) := by
      intro c
      simp [bw, Fintype.prod_bool, mul_comm]
    simp only [e]
    change ∑ c : (Bool → Option (BCover k)), ∏ b : Bool,
      (match c b with | none => s t | some c' => bw s z k c' (t + 1)) = _
    refine Eq.trans (Fintype.prod_sum (fun (_ : Bool) (o : Option (BCover k)) =>
      (match o with | none => s t | some c' => bw s z k c' (t + 1)))).symm ?_
    simp only [Fintype.sum_option, ih, bsum, Fintype.prod_bool]
    ring

/-- The union bound over a finite family. -/
theorem prob_le_sum {A ι : Type} [Fintype A] [Fintype ι] (P : A → Prop) (Q : ι → A → Prop)
    (h : ∀ y, P y → ∃ i, Q i y) :
    Reentry.Uniform2754.HighSource.probability P ≤
      ∑ i, Reentry.Uniform2754.HighSource.probability (Q i) := by
  classical
  simp only [Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.prob_eq_sum]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : P y
  · obtain ⟨i, hi⟩ := h y hy
    rw [if_pos hy]
    calc (1 : ℚ) = if Q i y then 1 else 0 := by rw [if_pos hi]
      _ ≤ ∑ i, if Q i y then (1 : ℚ) else 0 :=
        Finset.single_le_sum (f := fun i => if Q i y then (1 : ℚ) else 0)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  · rw [if_neg hy]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

#print axioms split_cover
#print axioms sum_bw
#print axioms prob_le_sum
end
end Short2755.Primary.RootGame.Alias29.Contacts
