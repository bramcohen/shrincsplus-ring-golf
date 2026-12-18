import Uniform2754HighSourceOrderedEventBGeneric
/-!
The b-process instance (amine-s1), third file.  DRAFT, UNTESTED (not built).  No `sorry`.  Leaf lemmas and alias bounds are hypotheses.

* `BLeaf Hi` : the geometric leaf lemmas for rabatelr-1 (start off the site, no resolve-and-arrive, resolved / departed / pinned helpers inert for the rest of the block).
* `bData` : the conditional process of a helper of `Hi` with history `bhist`; `bhist_succ_eq` its one-day law.
* `b_base_mass` : the all-false history has mass at least `P(Hi) (1 - eps_d)` (ruling (C)), `eps_d = ∑_{j<d} eta j`, `eta j` bounding the mass of resolving, arriving or being pinned on day `j`.
* `bBounds` : `TrueStepBounds` for `bData` under the alias hypotheses `hres harr hpin hbad` and the row hypotheses `alpha >= rho / (1 - eps)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable (k : Fin 3) (x : Ticket) (t0 : ℕ) (PS : Fin 4 → ℕ → Finset Site)

/-- The leaf lemmas of the b-process. -/
structure BLeaf (Hi : Ticket → Prop) : Prop where
  start_off : ∀ y, Hi y → ¬ onS k x y t0
  start_nopin : ∀ y, Hi y → pinAt k PS y t0 = none
  noRA : ∀ y, Hi y → ∀ d, d < 4 → ¬ onS k x y (t0 + d) →
    ¬ (resolves k x y (t0 + d) ∧ onS k x y (t0 + (d + 1)))
  pin_not_resolve : ∀ y, Hi y → ∀ d, d < 4 → (pinAt k PS y (t0 + (d + 1))).isSome →
    ¬ resolves k x y (t0 + d)
  resolved_inert : ∀ y, Hi y → ∀ j d, j < d → d < 4 → resolves k x y (t0 + j) →
    stB k x t0 PS y d = St.b →
    ¬ resolves k x y (t0 + d) ∧ ¬ onS k x y (t0 + (d + 1)) ∧ pinAt k PS y (t0 + (d + 1)) = none
  departed : ∀ y, Hi y → ∀ d, d < 4 → stB k x t0 PS y d = St.x →
    ¬ resolves k x y (t0 + d) ∧ ¬ onS k x y (t0 + (d + 1))
  pinned_inert : ∀ y, Hi y → ∀ d l, d < 4 → stB k x t0 PS y d = St.p l →
    ¬ resolves k x y (t0 + d) ∧ ¬ onS k x y (t0 + (d + 1))

/-- Day `j` is bad: the helper resolves it, arrives on the next date, or is pinned on the next date. -/
def badE (y : Ticket) (j : ℕ) : Prop :=
  resolves k x y (t0 + j) ∨ onS k x y (t0 + (j + 1)) ∨ (pinAt k PS y (t0 + (j + 1))).isSome

def epsB (η : ℕ → ℚ) (d : Fin 4) : ℚ := ∑ j ∈ Finset.range d.val, η j

def bData (Hi : Ticket → Prop) (pat : Pat) : CondData Ticket (Res × St) where
  W := Hi
  hist := fun d y => bhist k x t0 PS y d
  stat := Prod.snd
  pre := Prod.fst
  dflt := compDflt pat
  dflt_nonneg := (compData k x t0 Hi pat).dflt_nonneg
  dflt_pre := (compData k x t0 Hi pat).dflt_pre
  dflt_sum := (compData k x t0 Hi pat).dflt_sum
  hist_pre := by
    intro d y
    show (bhist k x t0 PS y (d.val + 1)).1 =
      Function.update (bhist k x t0 PS y d.val).1 d ((bhist k x t0 PS y (d.val + 1)).1 d)
    rw [bhist_succ_bits k x t0 PS d y]
    simp

theorem bhist_succ_eq (d : Fin 4) (y : Ticket) :
    bhist k x t0 PS y (d.val + 1) =
      (Function.update (bhist k x t0 PS y d.val).1 d (decide (resolves k x y (t0 + d.val))),
        stB k x t0 PS y (d.val + 1)) :=
  Prod.ext (bhist_succ_bits k x t0 PS d y) rfl

theorem pinEver_isSome (y : Ticket) :
    ∀ d, (pinEver k t0 PS y d).isSome → ∃ j, j ≤ d ∧ (pinAt k PS y (t0 + j)).isSome := by
  intro d
  induction d with
  | zero =>
    intro h
    exact ⟨0, le_rfl, by simpa [pinEver] using h⟩
  | succ d ih =>
    intro h
    simp only [pinEver] at h
    cases hp : pinEver k t0 PS y d with
    | some l =>
      obtain ⟨j, hj, hs⟩ := ih (by rw [hp]; rfl)
      exact ⟨j, by omega, hs⟩
    | none =>
      rw [hp] at h
      exact ⟨d + 1, le_rfl, h⟩

/-- The mass of the all-false background history (ruling (C)). -/
theorem b_base_mass {Hi : Ticket → Prop} (hl : BLeaf k x t0 PS Hi) (η : ℕ → ℚ)
    (hbad : ∀ j, j < 4 → probability (fun y => Hi y ∧ badE k x t0 PS y j) ≤ probability Hi * η j)
    (d : Fin 4) (h : Res × St) (hb : h.2 = St.b) (h0 : ∀ j, h.1 j = false) :
    probability Hi * (1 - epsB η d) ≤ probability (fun y => Hi y ∧ bhist k x t0 PS y d.val = h) := by
  have hd4 : d.val < 4 := d.isLt
  have key : ∀ y, Hi y → (Hi y ∧ bhist k x t0 PS y d.val = h) ∨
      ∃ j : Fin d.val, badE k x t0 PS y j.val := by
    intro y hy
    by_cases hB : bhist k x t0 PS y d.val = h
    · exact Or.inl ⟨hy, hB⟩
    · right
      by_cases e1 : (hist k x t0 y d.val).1 = h.1
      · have hs : stB k x t0 PS y d.val ≠ St.b := fun e =>
          hB (Prod.ext e1 (by show stB k x t0 PS y d.val = h.2; rw [e, hb]))
        have hsb := (stB_b_iff k x t0 PS y d.val).not.mp hs
        by_cases hon : onS k x y (t0 + d.val)
        · have hpos : 0 < d.val := by
            rcases Nat.eq_zero_or_pos d.val with h0' | h0'
            · exfalso; apply hl.start_off y hy; rw [h0', Nat.add_zero] at hon; exact hon
            · exact h0'
          refine ⟨⟨d.val - 1, by omega⟩, ?_⟩
          right; left
          show onS k x y (t0 + (d.val - 1 + 1))
          rw [Nat.sub_add_cancel hpos]; exact hon
        · by_cases hdp : ∃ j, j < d.val ∧ onS k x y (t0 + j)
          · obtain ⟨j, hj, hjon⟩ := hdp
            have hpos : 0 < j := by
              rcases Nat.eq_zero_or_pos j with h0' | h0'
              · exfalso; apply hl.start_off y hy; rw [h0', Nat.add_zero] at hjon; exact hjon
              · exact h0'
            refine ⟨⟨j - 1, by omega⟩, ?_⟩
            right; left
            show onS k x y (t0 + (j - 1 + 1))
            rw [Nat.sub_add_cancel hpos]; exact hjon
          · have hpe : pinEver k t0 PS y d.val ≠ none := fun e => hsb ⟨hon, hdp, e⟩
            have hsome : (pinEver k t0 PS y d.val).isSome := by
              cases hq : pinEver k t0 PS y d.val with
              | none => exact absurd hq hpe
              | some l => rfl
            obtain ⟨j, hj, hjs⟩ := pinEver_isSome k t0 PS y d.val hsome
            have hpos : 0 < j := by
              rcases Nat.eq_zero_or_pos j with h0' | h0'
              · exfalso
                rw [h0', Nat.add_zero] at hjs
                rw [hl.start_nopin y hy] at hjs
                exact absurd hjs (by simp)
              · exact h0'
            refine ⟨⟨j - 1, by omega⟩, ?_⟩
            right; right
            show (pinAt k PS y (t0 + (j - 1 + 1))).isSome
            rw [Nat.sub_add_cancel hpos]; exact hjs
      · have : ∃ j : Fin 4, (hist k x t0 y d.val).1 j ≠ h.1 j := by
          by_contra hcon
          push_neg at hcon
          exact e1 (funext hcon)
        obtain ⟨j, hj⟩ := this
        rw [h0 j] at hj
        have hj' : (hist k x t0 y d.val).1 j = true := by simpa using hj
        have hj2 : decide (j.val < d.val ∧ resolves k x y (t0 + j.val)) = true := hj'
        have hj3 := of_decide_eq_true hj2
        exact ⟨⟨j.val, hj3.1⟩, Or.inl hj3.2⟩
  have hm := base_mass (Hi := Hi) (Base := fun y => Hi y ∧ bhist k x t0 PS y d.val = h)
    (n := d.val) (fun j y => badE k x t0 PS y j.val) key
  have hs : ∑ j : Fin d.val, probability (fun y => Hi y ∧ badE k x t0 PS y j.val) ≤
      probability Hi * epsB η d := by
    calc ∑ j : Fin d.val, probability (fun y => Hi y ∧ badE k x t0 PS y j.val)
        ≤ ∑ j : Fin d.val, probability Hi * η j.val :=
          Finset.sum_le_sum fun j _ => hbad j.val (by have := j.isLt; omega)
      _ = probability Hi * epsB η d := by
          rw [← Finset.mul_sum]
          congr 1
          exact Fin.sum_univ_eq_sum_range η d.val
  linarith

/-- One background row bound: the pushforward mass is at most `rho / (1 - eps)`. -/
theorem b_row_le {Hi : Ticket → Prop} (hl : BLeaf k x t0 PS Hi) (η : ℕ → ℚ)
    (hbad : ∀ j, j < 4 → probability (fun y => Hi y ∧ badE k x t0 PS y j) ≤ probability Hi * η j)
    (heps : ∀ d : Fin 4, epsB η d < 1) (pat : Pat)
    (d : Fin 4) (h : Res × St) (hb : h.2 = St.b) (h0 : ∀ j, h.1 j = false)
    (hM : (bData k x t0 PS Hi pat).M d.val h ≠ 0) (σ : St) (b' : Bool) (F : Ticket → Prop) (ρ : ℚ)
    (hρ : 0 ≤ ρ) (hE : probability (fun y => Hi y ∧ F y) ≤ probability Hi * ρ)
    (hF : ∀ y, Hi y → bhist k x t0 PS y d.val = h → stB k x t0 PS y (d.val + 1) = σ →
      (bhist k x t0 PS y (d.val + 1)).1 d = b' → F y) :
    (bData k x t0 PS Hi pat).step.m d h σ b' ≤ ρ / (1 - epsB η d) := by
  rw [CondData.m_pos _ d h hM]
  show probability (fun y => Hi y ∧ bhist k x t0 PS y d.val = h ∧
        (bhist k x t0 PS y (d.val + 1)).2 = σ ∧ (bhist k x t0 PS y (d.val + 1)).1 d = b') /
      probability (fun y => Hi y ∧ bhist k x t0 PS y d.val = h) ≤ _
  have hM' : probability (fun y => Hi y ∧ bhist k x t0 PS y d.val = h) ≠ 0 := hM
  have hmass := b_base_mass k x t0 PS hl η hbad d h hb h0
  have hr := ratio_le (Hi := Hi) (Base := fun y => Hi y ∧ bhist k x t0 PS y d.val = h) (E := F)
    (heps d) hρ hmass hE (fun y hy => hy.1) hM'
  refine le_trans (div_le_div_of_nonneg_right ?_ (probNN _)) hr
  exact probMono fun y hy => ⟨⟨hy.1, hy.2.1⟩, hF y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2⟩

#print axioms b_base_mass
#print axioms b_row_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
