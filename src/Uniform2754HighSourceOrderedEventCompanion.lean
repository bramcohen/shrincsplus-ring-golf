import Uniform2754HighSourceOrderedEventKernel
import Uniform2754HighSourceTurnExact
/-!
The companion and diverged rows at Event level (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.  Leaf lemmas are hypotheses (`hdep`).

The process: a helper `y` conditioned on `Hi`, read day by day from date `t0`.  `hist k x t0 y d = (bits, status)` where `bits j` (for `j < d`) says that `y` Direct-resolves the date `t0 + j` (`resolves`), and the status is
`c` if `y` stands on the target's site at the date `t0 + d`, else `x` (a departed helper; the departed geometry keeps it inert for the rest of the block, hypothesis `hdep`).  No site is stored in the history.
* `hist_early` : the history at day `d` only reads sites up to `t0 + d` and directions before it (`Wide.start`, `Wide.before`, `Wide.ranks`), so `Hi` and `hist d = h` is `Exposed` at `t0 + d` (`exposed_hist`).
* `hist_succ` : one day later the bits are the old bits with bit `d` set to `resolves (t0 + d)`, and the status reads the next site.
* A companion that turns away from the target resolves the day and leaves (`geo_diverge`); one that follows stays and resolves iff the digit test passes (`resolves_follow_iff`).
* `comp_m` : the companion row is exactly `1/2` to (`x`, bit 1) and `1/2` to (`c`, bit `pat d`), on every history of status `c` (`turnExact` on the exposed history event; the default row on a history of mass 0).
* `companionBounds` : `TrueStepBounds` for the companion process.  The b and pin rows hold with mass 0 (the process has no `b` or `p` status), the `x` rows from `hdep`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable (k : Fin 3) (x : Ticket) (t0 : ℕ)

/-- The `Direct` reading of a day: stand on the target's sibling the next date, or send to it with a high enough digit. -/
def resolves (y : Ticket) (t : ℕ) : Prop :=
  (Event.path k y).site (t + 1) = Sibling (Event.path k x) t ∨
    (Sibling (Event.path k y) t = Sibling (Event.path k x) t ∧ Event.digits x t ≤ Event.digits y t)

theorem site_succ (y : Ticket) (t : ℕ) :
    (Event.path k y).site (t + 1) = step ((Event.path k y).site t) (Event.turn y t) :=
  (Event.path k y).follows t

theorem sib_eq (y : Ticket) (t : ℕ) :
    Sibling (Event.path k y) t = step ((Event.path k y).site t) (!(Event.turn y t)) := rfl

theorem digits_replace {n : ℕ} (y : Ticket) (a : ℕ) (b : Bits n) :
    Event.digits (Wide.replace y a b) = Event.digits y := by
  unfold Event.digits
  rw [Wide.ranks]

theorem resolves_replace {n : ℕ} (y : Ticket) (a : ℕ) (b : Bits n) (t : ℕ) (hta : t < a) (ht : t < 46) :
    resolves k x (Wide.replace y a b) t ↔ resolves k x y t := by
  have h1 : (Event.path k (Wide.replace y a b)).site (t + 1) = (Event.path k y).site (t + 1) :=
    Wide.start k y a b (by omega) (by omega)
  have h2 : (Event.path k (Wide.replace y a b)).site t = (Event.path k y).site t :=
    Wide.start k y a b (by omega) (by omega)
  have h3 : Event.turn (Wide.replace y a b) t = Event.turn y t := Wide.before y a b hta ht
  simp only [resolves, sib_eq, h1, h2, h3, digits_replace]

/-- The block history of a helper: bits of the resolved days before `d`, and the status at date `t0 + d`. -/
def hist (y : Ticket) (d : ℕ) : Res × St :=
  (fun j => decide (j.val < d ∧ resolves k x y (t0 + j.val)),
   if (Event.path k y).site (t0 + d) = (Event.path k x).site (t0 + d) then St.c else St.x)

theorem hist_early {n : ℕ} (y : Ticket) (a : ℕ) (b : Bits n) (d : ℕ) (hd : t0 + d ≤ 46)
    (ha : t0 + d ≤ a) : hist k x t0 (Wide.replace y a b) d = hist k x t0 y d := by
  unfold hist
  refine Prod.ext ?_ ?_
  · funext j
    by_cases hj : j.val < d
    · have e := resolves_replace k x y a b (t0 + j.val) (by omega) (by omega)
      simp only [hj, true_and]
      exact decide_eq_decide.mpr e
    · simp [hj]
  · show (if (Event.path k (Wide.replace y a b)).site (t0 + d) = _ then St.c else St.x) = _
    rw [Wide.start k y a b ha hd]

theorem exposed_hist {Hi : Ticket → Prop} (hexp : Exposed k t0 Hi) (d : ℕ) (hd : t0 + d ≤ 46)
    (h : Res × St) : Exposed k (t0 + d) (fun y => Hi y ∧ hist k x t0 y d = h) := by
  intro a ha n y b e
  refine ⟨hexp.later (by omega) a ha n y b e.1, ?_⟩
  rw [hist_early k x t0 y a b d hd ha]
  exact e.2

theorem hist_succ (d : Fin 4) (y : Ticket) :
    hist k x t0 y (d.val + 1) =
      (Function.update (hist k x t0 y d.val).1 d (decide (resolves k x y (t0 + d.val))),
        if (Event.path k y).site (t0 + (d.val + 1)) = (Event.path k x).site (t0 + (d.val + 1))
        then St.c else St.x) := by
  refine Prod.ext ?_ rfl
  funext j
  by_cases hj : j = d
  · subst hj
    simp [hist]
  · have hne : j.val ≠ d.val := fun e => hj (Fin.ext e)
    by_cases hl : j.val < d.val
    · have h2 : j.val < d.val + 1 := by omega
      have h3 : j.val ≤ d.val := by omega
      have h4 : j < d := hl
      have h5 : j ≤ d := le_of_lt h4
      simp [hist, Function.update_apply, hj, hl, h2, h3, h4, h5]
    · have h2 : ¬ j.val < d.val + 1 := by omega
      have h3 : ¬ j.val ≤ d.val := by omega
      have h4 : ¬ j < d := hl
      have h5 : ¬ j ≤ d := fun e => h3 e
      simp [hist, Function.update_apply, hj, hl, h2, h3, h4, h5]

/-- Following the target keeps the site. -/
theorem geo_follow (y : Ticket) (t : ℕ) (hs : (Event.path k y).site t = (Event.path k x).site t)
    (ht : Event.turn y t = Event.turn x t) :
    (Event.path k y).site (t + 1) = (Event.path k x).site (t + 1) := by
  rw [site_succ, site_succ, hs, ht]

/-- Turning away lands on the sibling, which is not the target's next site. -/
theorem geo_diverge (y : Ticket) (t : ℕ) (hs : (Event.path k y).site t = (Event.path k x).site t)
    (ht : Event.turn y t = !(Event.turn x t)) :
    (Event.path k y).site (t + 1) = Sibling (Event.path k x) t ∧
      (Event.path k y).site (t + 1) ≠ (Event.path k x).site (t + 1) := by
  have e : (Event.path k y).site (t + 1) = Sibling (Event.path k x) t := by
    rw [site_succ, sib_eq, hs, ht]
  refine ⟨e, ?_⟩
  rw [e, sib_eq, site_succ]
  exact (stepDiff _ _).symm

theorem resolves_diverge (y : Ticket) (t : ℕ) (hs : (Event.path k y).site t = (Event.path k x).site t)
    (ht : Event.turn y t = !(Event.turn x t)) : resolves k x y t :=
  Or.inl (geo_diverge k x y t hs ht).1

theorem resolves_follow_iff (y : Ticket) (t : ℕ) (hs : (Event.path k y).site t = (Event.path k x).site t)
    (ht : Event.turn y t = Event.turn x t) :
    resolves k x y t ↔ Event.digits x t ≤ Event.digits y t := by
  have hsib : Sibling (Event.path k y) t = Sibling (Event.path k x) t := by
    rw [sib_eq, sib_eq, hs, ht]
  have hno : (Event.path k y).site (t + 1) ≠ Sibling (Event.path k x) t := by
    rw [geo_follow k x y t hs ht, sib_eq, site_succ]
    exact stepDiff _ _
  unfold resolves
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact absurd h hno
    · exact h
  · intro h
    exact Or.inr ⟨hsib, h⟩

/-- The two successors of a companion history: it turns away (`x`, bit 1) or follows (`c`, bit `pat d`). -/
def compU (d : Fin 4) (h : Res × St) : Res × St := (Function.update h.1 d true, St.x)

def compV (pat : Pat) (d : Fin 4) (h : Res × St) : Res × St := (Function.update h.1 d (pat d), St.c)

/-- The default row of the companion process: the model's companion row. -/
def compDflt (pat : Pat) (d : Fin 4) (h h' : Res × St) : ℚ :=
  if h.2 = St.c then
    (if h' = compU d h then (1 : ℚ) / 2 else 0) + (if h' = compV pat d h then (1 : ℚ) / 2 else 0)
  else 0

def compData (Hi : Ticket → Prop) (pat : Pat) : CondData Ticket (Res × St) where
  W := Hi
  hist := fun d y => hist k x t0 y d
  stat := Prod.snd
  pre := Prod.fst
  dflt := compDflt pat
  dflt_nonneg := by
    intro d h h'
    unfold compDflt
    split_ifs <;> norm_num
  dflt_pre := by
    intro d h h' hne
    unfold compDflt at hne
    by_cases hc : h.2 = St.c
    · by_cases e1 : h' = compU d h
      · subst e1; simp [compU]
      · by_cases e2 : h' = compV pat d h
        · subst e2; simp [compV]
        · exfalso; apply hne; simp [hc, e1, e2]
    · exfalso; apply hne; simp [hc]
  dflt_sum := by
    intro d h
    unfold compDflt
    by_cases hc : h.2 = St.c
    · simp only [if_pos hc]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      norm_num
    · simp [hc]
  hist_pre := by
    intro d y
    have := hist_succ k x t0 d y
    show (hist k x t0 y (d.val + 1)).1 = Function.update (hist k x t0 y d.val).1 d ((hist k x t0 y (d.val + 1)).1 d)
    rw [this]
    simp

/-- The stat of a history is read off `hist`. -/
theorem hist_stat_c (y : Ticket) (d : ℕ) (hy : (hist k x t0 y d).2 = St.c) :
    (Event.path k y).site (t0 + d) = (Event.path k x).site (t0 + d) := by
  by_contra hne
  simp [hist, hne] at hy

theorem hist_stat_x (y : Ticket) (d : ℕ) (hy : (hist k x t0 y d).2 = St.x) :
    (Event.path k y).site (t0 + d) ≠ (Event.path k x).site (t0 + d) := by
  intro he
  simp [hist, he] at hy

/-- Row of a companion history: where the successor history goes. -/
theorem succ_diverge (d : Fin 4) (y : Ticket) (hy : (hist k x t0 y d.val).2 = St.c)
    (ht : Event.turn y (t0 + d.val) = !(Event.turn x (t0 + d.val))) :
    hist k x t0 y (d.val + 1) = compU d (hist k x t0 y d.val) := by
  unfold compU
  have hs := hist_stat_c k x t0 y d.val hy
  obtain ⟨_, hne⟩ := geo_diverge k x y (t0 + d.val) hs ht
  rw [hist_succ, decide_eq_true (resolves_diverge k x y _ hs ht)]
  have hne' : (Event.path k y).site (t0 + (d.val + 1)) ≠ (Event.path k x).site (t0 + (d.val + 1)) := by
    simpa [add_assoc] using hne
  simp [hne']

theorem succ_follow (d : Fin 4) (y : Ticket) (pat : Pat) (hy : (hist k x t0 y d.val).2 = St.c)
    (ht : Event.turn y (t0 + d.val) = Event.turn x (t0 + d.val))
    (hw : pat d = decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val))) :
    hist k x t0 y (d.val + 1) = compV pat d (hist k x t0 y d.val) := by
  unfold compV
  have hs := hist_stat_c k x t0 y d.val hy
  have hsucc := geo_follow k x y _ hs ht
  have hr := resolves_follow_iff k x y _ hs ht
  rw [hist_succ, hw]
  have : decide (resolves k x y (t0 + d.val)) = decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val)) :=
    decide_eq_decide.mpr hr
  rw [this]
  simp only [Nat.add_assoc] at hsucc ⊢
  simp [hsucc]

/-- A history of status `x` stays departed and writes bit 0 (`hdep`). -/
theorem succ_departed (d : Fin 4) (y : Ticket) (hy : (hist k x t0 y d.val).2 = St.x)
    (hdep : (Event.path k y).site (t0 + d.val) ≠ (Event.path k x).site (t0 + d.val) →
      (Event.path k y).site (t0 + d.val + 1) ≠ (Event.path k x).site (t0 + d.val + 1) ∧
        ¬ resolves k x y (t0 + d.val)) :
    hist k x t0 y (d.val + 1) = (Function.update (hist k x t0 y d.val).1 d false, St.x) := by
  obtain ⟨h1, h2⟩ := hdep (hist_stat_x k x t0 y d.val hy)
  rw [hist_succ, decide_eq_false h2]
  simp only [Nat.add_assoc] at h1 ⊢
  simp [h1]

/-- A history with a status other than `c` and `x` has no mass. -/
theorem M_zero_of_stat {Hi : Ticket → Prop} (pat : Pat) (d : ℕ) (h : Res × St)
    (hc : h.2 ≠ St.c) (hx : h.2 ≠ St.x) : (compData k x t0 Hi pat).M d h = 0 := by
  unfold CondData.M
  refine prob_zero _ fun y hy => ?_
  have e : (hist k x t0 y d) = h := hy.2
  have : (hist k x t0 y d).2 = h.2 := by rw [e]
  by_cases hs : (Event.path k y).site (t0 + d) = (Event.path k x).site (t0 + d)
  · simp [hist, hs] at this; exact hc this.symm
  · simp [hist, hs] at this; exact hx this.symm

theorem m_other_zero {Hi : Ticket → Prop} (pat : Pat) (d : Fin 4) (h : Res × St)
    (hc : h.2 ≠ St.c) (hx : h.2 ≠ St.x) (σ : St) (b : Bool) :
    (compData k x t0 Hi pat).step.m d h σ b = 0 := by
  rw [CondData.m_zero _ d h (M_zero_of_stat k x t0 pat d.val h hc hx)]
  refine Finset.sum_eq_zero fun h' _ => ?_
  have : (compData k x t0 Hi pat).dflt d h h' = 0 := by
    show compDflt pat d h h' = 0
    simp [compDflt, hc]
  rw [this]
  simp

theorem m_departed_zero {Hi : Ticket → Prop} (pat : Pat) (d : Fin 4) (h : Res × St)
    (hx : h.2 = St.x)
    (hdep : ∀ y, Hi y → (Event.path k y).site (t0 + d.val) ≠ (Event.path k x).site (t0 + d.val) →
      (Event.path k y).site (t0 + d.val + 1) ≠ (Event.path k x).site (t0 + d.val + 1) ∧
        ¬ resolves k x y (t0 + d.val)) (σ : St) (b : Bool) (hne : ¬ (σ = St.x ∧ b = false)) :
    (compData k x t0 Hi pat).step.m d h σ b = 0 := by
  by_cases hM : (compData k x t0 Hi pat).M d.val h = 0
  · rw [CondData.m_zero _ d h hM]
    refine Finset.sum_eq_zero fun h' _ => ?_
    have : (compData k x t0 Hi pat).dflt d h h' = 0 := by
      show compDflt pat d h h' = 0
      simp [compDflt, hx]
    rw [this]
    simp
  · rw [CondData.m_pos _ d h hM]
    have : probability (fun y => (compData k x t0 Hi pat).W y ∧ (compData k x t0 Hi pat).hist d.val y = h ∧
        (compData k x t0 Hi pat).stat ((compData k x t0 Hi pat).hist (d.val + 1) y) = σ ∧
        (compData k x t0 Hi pat).pre ((compData k x t0 Hi pat).hist (d.val + 1) y) d = b) = 0 := by
      refine prob_zero _ fun y hy => ?_
      obtain ⟨hW, hh, hσ, hb⟩ := hy
      have hyx : (hist k x t0 y d.val).2 = St.x := by rw [show hist k x t0 y d.val = h from hh]; exact hx
      have hs := succ_departed k x t0 d y hyx (hdep y hW)
      change (hist k x t0 y (d.val + 1)).2 = σ at hσ
      change (hist k x t0 y (d.val + 1)).1 d = b at hb
      rw [hs] at hσ hb
      simp at hσ hb
      exact hne ⟨hσ.symm, hb⟩
    rw [this, zero_div]

/-- A history of status `c` has mass zero when nobody stands on the target's site (the diverged instance). -/
theorem M_zero_of_gone {Hi : Ticket → Prop} (pat : Pat) (d : Fin 4) (h : Res × St) (hc : h.2 = St.c)
    (hgone : ∀ y, Hi y → (Event.path k y).site (t0 + d.val) ≠ (Event.path k x).site (t0 + d.val)) :
    (compData k x t0 Hi pat).M d.val h = 0 := by
  unfold CondData.M
  refine prob_zero _ fun y hy => ?_
  have e : (hist k x t0 y d.val) = h := hy.2
  have hyc : (hist k x t0 y d.val).2 = St.c := by rw [e]; exact hc
  exact hgone y hy.1 (hist_stat_c k x t0 y d.val hyc)

/-- The companion row formula, as a function of the two successors. -/
def compRow (pat : Pat) (d : Fin 4) (σ : St) (b : Bool) : ℚ :=
  (if St.x = σ ∧ true = b then (1 : ℚ) / 2 else 0) + (if St.c = σ ∧ pat d = b then (1 : ℚ) / 2 else 0)

theorem comp_m_zero {Hi : Ticket → Prop} (pat : Pat) (d : Fin 4) (h : Res × St) (hc : h.2 = St.c)
    (hM : (compData k x t0 Hi pat).M d.val h = 0) (σ : St) (b : Bool) :
    (compData k x t0 Hi pat).step.m d h σ b = compRow pat d σ b := by
  rw [CondData.m_zero _ d h hM]
  show ∑ h' : Res × St, (if h'.2 = σ ∧ h'.1 d = b then compDflt pat d h h' else 0) = _
  have e : ∀ h' : Res × St, (if h'.2 = σ ∧ h'.1 d = b then compDflt pat d h h' else 0) =
      (if h' = compU d h then (if St.x = σ ∧ true = b then (1 : ℚ) / 2 else 0) else 0) +
        (if h' = compV pat d h then (if St.c = σ ∧ pat d = b then (1 : ℚ) / 2 else 0) else 0) := by
    intro h'
    have hne : compU d h ≠ compV pat d h := by simp [compU, compV]
    by_cases h1 : h' = compU d h
    · have h2 : h' ≠ compV pat d h := fun e => hne (h1.symm.trans e)
      rw [if_pos h1, if_neg h2, add_zero]
      subst h1
      simp [compDflt, hc, hne, compU, compV]
    · by_cases h2 : h' = compV pat d h
      · rw [if_neg h1, if_pos h2, zero_add]
        subst h2
        simp [compDflt, hc, hne.symm, compV, compU]
      · rw [if_neg h1, if_neg h2]
        simp [compDflt, hc, h1, h2]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [compRow]

theorem comp_m_pos {Hi : Ticket → Prop} (hexp : Exposed k t0 Hi) (ht : t0 + 4 < 46) (pat : Pat)
    (hwin : ∀ (y : Ticket) (d : Fin 4), Hi y →
      pat d = decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val)))
    (d : Fin 4) (h : Res × St) (hc : h.2 = St.c)
    (hM : (compData k x t0 Hi pat).M d.val h ≠ 0) (σ : St) (b : Bool) :
    (compData k x t0 Hi pat).step.m d h σ b = compRow pat d σ b := by
  have hd4 : d.val < 4 := d.isLt
  rw [CondData.m_pos _ d h hM]
  show probability (fun y => Hi y ∧ hist k x t0 y d.val = h ∧ (hist k x t0 y (d.val + 1)).2 = σ ∧
        (hist k x t0 y (d.val + 1)).1 d = b) /
      probability (fun y => Hi y ∧ hist k x t0 y d.val = h) = compRow pat d σ b
  have hM' : probability (fun y => Hi y ∧ hist k x t0 y d.val = h) ≠ 0 := hM
  have hex := exposed_hist k x t0 hexp d.val (by omega) h
  have hbit : ∀ y : Ticket, Hi y ∧ hist k x t0 y d.val = h →
      (Event.turn y (t0 + d.val) = !(Event.turn x (t0 + d.val)) →
        hist k x t0 y (d.val + 1) = compU d h) ∧
      (Event.turn y (t0 + d.val) = Event.turn x (t0 + d.val) →
        hist k x t0 y (d.val + 1) = compV pat d h) := by
    intro y hy
    have hyc : (hist k x t0 y d.val).2 = St.c := by rw [hy.2]; exact hc
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := succ_diverge k x t0 d y hyc e
      rw [hy.2] at this
      exact this
    · have := succ_follow k x t0 d y pat hyc e (hwin y d hy.1)
      rw [hy.2] at this
      exact this
  have hcases : ∀ y : Ticket, Event.turn y (t0 + d.val) = !(Event.turn x (t0 + d.val)) ∨
      Event.turn y (t0 + d.val) = Event.turn x (t0 + d.val) := by
    intro y
    cases ha : Event.turn y (t0 + d.val) <;> cases hb : Event.turn x (t0 + d.val) <;> simp
  have hU2 : (compU d h).2 = St.x := rfl
  have hV2 : (compV pat d h).2 = St.c := rfl
  have hU1 : (compU d h).1 d = true := by simp [compU]
  have hV1 : (compV pat d h).1 d = pat d := by simp [compV]
  by_cases hA : St.x = σ ∧ true = b
  · obtain ⟨rfl, rfl⟩ := hA
    have hN : probability (fun y => Hi y ∧ hist k x t0 y d.val = h ∧
        (hist k x t0 y (d.val + 1)).2 = St.x ∧ (hist k x t0 y (d.val + 1)).1 d = true) =
        probability (fun y => (Hi y ∧ hist k x t0 y d.val = h) ∧
          Event.turn y (t0 + d.val) = !(Event.turn x (t0 + d.val))) := by
      refine prob_congr fun y => ?_
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        rcases hcases y with e | e
        · exact e
        · have := (hbit y ⟨h1, h2⟩).2 e
          rw [this, hV2] at h3
          exact absurd h3 (by simp)
      · rintro ⟨⟨h1, h2⟩, e⟩
        have := (hbit y ⟨h1, h2⟩).1 e
        refine ⟨h1, h2, ?_, ?_⟩
        · rw [this, hU2]
        · rw [this, hU1]
    rw [hN, turnExact hex (by omega) _]
    have : compRow pat d St.x true = (1 : ℚ) / 2 := by simp [compRow]
    rw [this, div_eq_iff hM']
    ring
  · by_cases hB : St.c = σ ∧ pat d = b
    · obtain ⟨rfl, rfl⟩ := hB
      have hN : probability (fun y => Hi y ∧ hist k x t0 y d.val = h ∧
          (hist k x t0 y (d.val + 1)).2 = St.c ∧ (hist k x t0 y (d.val + 1)).1 d = pat d) =
          probability (fun y => (Hi y ∧ hist k x t0 y d.val = h) ∧
            Event.turn y (t0 + d.val) = Event.turn x (t0 + d.val)) := by
        refine prob_congr fun y => ?_
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨⟨h1, h2⟩, ?_⟩
          rcases hcases y with e | e
          · have := (hbit y ⟨h1, h2⟩).1 e
            rw [this, hU2] at h3
            exact absurd h3 (by simp)
          · exact e
        · rintro ⟨⟨h1, h2⟩, e⟩
          have := (hbit y ⟨h1, h2⟩).2 e
          refine ⟨h1, h2, ?_, ?_⟩
          · rw [this, hV2]
          · rw [this, hV1]
      rw [hN, turnExact hex (by omega) _]
      have : compRow pat d St.c (pat d) = (1 : ℚ) / 2 := by simp [compRow]
      rw [this, div_eq_iff hM']
      ring
    · have hN : probability (fun y => Hi y ∧ hist k x t0 y d.val = h ∧
          (hist k x t0 y (d.val + 1)).2 = σ ∧ (hist k x t0 y (d.val + 1)).1 d = b) = 0 := by
        refine prob_zero _ fun y hy => ?_
        obtain ⟨h1, h2, h3, h4⟩ := hy
        rcases hcases y with e | e
        · have := (hbit y ⟨h1, h2⟩).1 e
          rw [this, hU2] at h3
          rw [this, hU1] at h4
          exact hA ⟨h3, h4⟩
        · have := (hbit y ⟨h1, h2⟩).2 e
          rw [this, hV2] at h3
          rw [this, hV1] at h4
          exact hB ⟨h3, h4⟩
      rw [hN, zero_div]
      unfold compRow
      rw [if_neg hA, if_neg hB]
      norm_num

/-- Assembling the bounds from the companion rows and the departed rows. -/
theorem bounds_of {Hi : Ticket → Prop} (pat : Pat) (Rw : Rows) (hR : Rw.Good)
    (hcm : ∀ (d : Fin 4) (h : Res × St), h.2 = St.c → ∀ (σ : St) (b : Bool),
      (compData k x t0 Hi pat).step.m d h σ b = compRow pat d σ b)
    (hdp : ∀ (d : Fin 4) (h : Res × St), h.2 = St.x → ∀ (σ : St) (b : Bool),
      ¬ (σ = St.x ∧ b = false) → (compData k x t0 Hi pat).step.m d h σ b = 0) :
    TrueStepBounds (compData k x t0 Hi pat).step Rw pat where
  mass := fun d h => CondData.mass_le _ d h
  b_res := fun d h hs => by
    have hs' : h.2 = St.b := hs
    rw [m_other_zero k x t0 pat d h (by simp [hs']) (by simp [hs'])]
    exact (hR d).1.1
  b_arr := fun d h hs => by
    have hs' : h.2 = St.b := hs
    rw [m_other_zero k x t0 pat d h (by simp [hs']) (by simp [hs'])]
    exact (hR d).1.2.2
  b_c1 := fun d h hs => by
    have hs' : h.2 = St.b := hs
    exact m_other_zero k x t0 pat d h (by simp [hs']) (by simp [hs']) _ _
  b_x := fun d h hs => by
    have hs' : h.2 = St.b := hs
    exact ⟨m_other_zero k x t0 pat d h (by simp [hs']) (by simp [hs']) _ _,
      m_other_zero k x t0 pat d h (by simp [hs']) (by simp [hs']) _ _⟩
  b_pin := fun d h e hs => by
    have hs' : h.2 = St.b := hs
    rw [m_other_zero k x t0 pat d h (by simp [hs']) (by simp [hs']) _ _]
    exact ⟨(hR d).2 e, m_other_zero k x t0 pat d h (by simp [hs']) (by simp [hs']) _ _⟩
  c_div := fun d h hs => by
    have hs' : h.2 = St.c := hs
    rw [hcm d h hs']
    simp [compRow]
  c_fol := fun d h hs => by
    have hs' : h.2 = St.c := hs
    rw [hcm d h hs']
    cases hp : pat d <;> simp [compRow, hp]
  c_oth := fun d h hs => by
    have hs' : h.2 = St.c := hs
    refine ⟨?_, ?_, ?_, ?_, fun e => ⟨?_, ?_⟩⟩ <;> rw [hcm d h hs'] <;>
      cases hp : pat d <;> simp [compRow, hp]
  abs_row := fun d h hs σ b hne => by
    rcases hs with hs | ⟨e, he⟩
    · have hx : h.2 = St.x := hs
      have hne' : ¬ (σ = St.x ∧ b = false) := by
        intro hh; apply hne; rw [hs]; exact hh
      exact hdp d h hx σ b hne'
    · have he' : h.2 = St.p e := he
      exact m_other_zero k x t0 pat d h (by simp [he']) (by simp [he']) σ b

/-- **Companion instance.**  Every helper of `Hi` stands on the target's site at `t0` and the departed geometry (`hdep`) keeps a helper that left it inert. -/
theorem companionBounds {Hi : Ticket → Prop} (hexp : Exposed k t0 Hi) (ht : t0 + 4 < 46) (pat : Pat)
    (Rw : Rows) (hR : Rw.Good)
    (hcmp : ∀ y, Hi y → (Event.path k y).site t0 = (Event.path k x).site t0)
    (hwin : ∀ (y : Ticket) (d : Fin 4), Hi y →
      pat d = decide (Event.digits x (t0 + d.val) ≤ Event.digits y (t0 + d.val)))
    (hdep : ∀ (y : Ticket) (t s : ℕ), Hi y → t0 ≤ s → s < t → t < t0 + 4 →
      (Event.path k y).site s = (Event.path k x).site s →
      (Event.path k y).site t ≠ (Event.path k x).site t →
      (Event.path k y).site (t + 1) ≠ (Event.path k x).site (t + 1) ∧ ¬ resolves k x y t) :
    TrueStepBounds (compData k x t0 Hi pat).step Rw pat := by
  refine bounds_of k x t0 pat Rw hR ?_ ?_
  · intro d h hc σ b
    by_cases hM : (compData k x t0 Hi pat).M d.val h = 0
    · exact comp_m_zero k x t0 pat d h hc hM σ b
    · exact comp_m_pos k x t0 hexp ht pat hwin d h hc hM σ b
  · intro d h hx σ b hne
    refine m_departed_zero k x t0 pat d h hx ?_ σ b hne
    intro y hy hoff
    have hpos : 0 < d.val := by
      rcases Nat.eq_zero_or_pos d.val with h0 | h0
      · exfalso; apply hoff; rw [h0, Nat.add_zero]; exact hcmp y hy
      · exact h0
    exact hdep y (t0 + d.val) t0 hy le_rfl (by omega) (by have := d.isLt; omega) (hcmp y hy) hoff

/-- **Diverged instance.**  Nobody of `Hi` is on the target's site during the block, and the departed geometry keeps them inert (`hgone`). -/
theorem divergedBounds {Hi : Ticket → Prop} (pat : Pat) (Rw : Rows) (hR : Rw.Good)
    (hgone : ∀ (y : Ticket) (t : ℕ), Hi y → t0 ≤ t → t < t0 + 4 →
      (Event.path k y).site t ≠ (Event.path k x).site t ∧
        (Event.path k y).site (t + 1) ≠ (Event.path k x).site (t + 1) ∧ ¬ resolves k x y t) :
    TrueStepBounds (compData k x t0 Hi pat).step Rw pat := by
  refine bounds_of k x t0 pat Rw hR ?_ ?_
  · intro d h hc σ b
    have hM := M_zero_of_gone k x t0 pat d h hc
      (fun y hy => (hgone y (t0 + d.val) hy (by omega) (by have := d.isLt; omega)).1)
    exact comp_m_zero k x t0 pat d h hc hM σ b
  · intro d h hx σ b hne
    refine m_departed_zero k x t0 pat d h hx ?_ σ b hne
    intro y hy _
    have := hgone y (t0 + d.val) hy (by omega) (by have := d.isLt; omega)
    exact this.2

#print axioms companionBounds
#print axioms divergedBounds

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
