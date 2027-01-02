import Uniform2752RetainedSweep
import Uniform2752InteriorBandOwnerFiber
import Uniform2752InteriorBandReleaseCount
import Uniform2752RetainedContact

/-! RetainedContact2752 §4. A last record is either fresh or
released at a known site. A nonhead uses the basic component plus
exit excesses. A prescribed marker head uses its last record only. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local
open Finset Contacts Labels
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

def basicPrice (u q s : ℕ) :=
  max (q : ℚ) ((q : ℚ) * 2048 * Fresh.hits u (2^s) / (((u-1)*2^s : ℕ) : ℚ))

def fresh (u w s z : ℕ) :=
  2048 * ((Fresh.ownerPairs u w (2^s) z).card : ℚ) / (((u-1)*2^s : ℕ) : ℚ)

theorem fresh_le {u w q z : ℕ} (hw : w < u) (hz : z < 2049) (hq : 0 < q) (s : ℕ) :
    fresh u w s z ≤ basicPrice u q s / q := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_max_right _ _)
  unfold fresh
  rw [div_mul_eq_mul_div,mul_comm _ (q:ℚ),← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Fresh.owner_count hw hz _)) (by positivity)) (by positivity)

def delta (a d z : ℕ) : ℚ :=
  if d ≤ 10 ∧ (Fresh.fiber a (2^d) z).Nonempty then 2^(11-d)-1 else 0

theorem delta_nn (a d z : ℕ) : 0 ≤ delta a d z := by
  unfold delta
  split
  · exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  · exact le_rfl

theorem released (a d z : ℕ) : Fresh.released a d z ≤ 1 + delta a d z := by
  unfold delta
  split
  · rename_i h
    rw [add_comm,sub_add_cancel]
    exact Fresh.short_lag _ _ _ h.1
  · rename_i h
    rw [add_zero]
    by_cases l : d ≤ 10
    · have e := not_nonempty_iff_eq_empty.mp (fun hn => h ⟨l,hn⟩)
      simp [Fresh.released,e]
    · exact Fresh.long_lag _ _ _ (by omega)

theorem release_basic (a d z q u s : ℕ) (pos : 0 < q) :
    Fresh.released a d z - delta a d z ≤ basicPrice u q s / q := by
  refine (sub_le_iff_le_add.mpr (released a d z)).trans ?_
  rw [le_div_iff₀ (by positivity : (0:ℚ) < q),one_mul]
  exact le_max_left _ _

def exitPrice (u e s : ℕ) (guard : Bool) :=
  if guard then 3*e else if 11 ≤ s then e + if u = 16 ∧ s ≤ 14 then 2 else 0 else 0

def activeExit (s t : ℕ) (guard : Bool) : Prop :=
  s = t+11 ∨ guard = true ∧ s = t+10

theorem common_block {s t : ℕ} {g : Bool} (hs : s ≤ 45) (hg : g = true → s = 44)
    (h : activeExit s t g) : 11 ≤ s ∧ t/4 = (s-11)/4 ∧ t/4 ≤ 8 := by
  rcases h with h|⟨a,b⟩
  · omega
  · have := hg a
    omega

variable {L : Type}

theorem exit_sum {u e s z : ℕ} {g : Bool} (hs : s ≤ 45) (hg : g = true → s = 44)
    (E : Finset L) (turn start : L → ℕ) (active : ∀ x ∈ E, activeExit s (turn x) g)
    (limit : ∀ b ≤ 8, (∀ x ∈ E, turn x / 4 = b) →
      E.card ≤ e + if u = 16 ∧ b = 0 then 2 else 0) :
    ∑ x ∈ E, delta (start x) (s-(turn x+1)) z ≤ (exitPrice u e s g : ℚ) := by
  by_cases h : E.Nonempty
  · obtain ⟨x,hx⟩ := h
    have p := common_block hs hg (active x hx)
    have r := limit ((s-11)/4) (by omega)
      (fun y hy => (common_block hs hg (active y hy)).2.1)
    have cap : ∀ y ∈ E, delta (start y) (s-(turn y+1)) z ≤
        (if g then (3:ℚ) else 1) := by
      intro y hy
      unfold delta
      split
      · rcases active y hy with h|⟨a,h⟩
        · rw [show s-(turn y+1) = 10 by omega]
          cases g <;> norm_num
        · rw [show s-(turn y+1) = 9 by omega,a]
          norm_num
      · split <;> norm_num
    refine (sum_le_sum cap).trans ?_
    rw [sum_const,nsmul_eq_mul]
    cases g
    · simp only [Bool.false_eq_true,if_false,mul_one,exitPrice,if_pos p.1]
      exact_mod_cast (by split_ifs at * <;> omega :
        E.card ≤ e + if u = 16 ∧ s ≤ 14 then 2 else 0)
    · have se := hg rfl
      have le : E.card ≤ e := by split at r <;> omega
      simp only [exitPrice,if_true,Nat.cast_mul,Nat.cast_ofNat]
      linarith [show (E.card : ℚ) ≤ e from Nat.cast_le.mpr le]
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    positivity

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local

/-! RetainedContact2752 §4. Sum over the eligible labels of one
nonhead. Subtract exit excesses on the actual exit labels only.
The basic price loses one unit per excluded label. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local
open Finset Contacts Labels
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {L : Type} [Fintype L]

structure Eligible (L : Type) [Fintype L] (u e s z D : ℕ) (guard : Bool) (weight : L → ℚ) where
  pool : Finset L
  exits : Finset L
  subset : exits ⊆ pool
  distinct : pool.card + D ≤ Fintype.card L
  zero : ∀ l ∉ pool, weight l = 0
  turn : L → ℕ
  start : L → ℕ
  active : ∀ l ∈ exits, activeExit s (turn l) guard
  limit : ∀ b ≤ 8, (∀ l ∈ exits, turn l / 4 = b) →
    exits.card ≤ e + if u = 16 ∧ b = 0 then 2 else 0
  last : ∀ l ∈ exits, weight l * 2048 ≤ Fresh.released (start l) (s-(turn l+1)) z
  other : ∀ l ∈ pool, l ∉ exits →
    (∃ w < u, weight l * 2048 ≤ fresh u w s z) ∨
    (∃ a d, weight l * 2048 ≤ Fresh.released a d z - delta a d z)

variable {u e s z D : ℕ} {g : Bool} {weight : L → ℚ}

def nonhead (u q e s D : ℕ) (g : Bool) :=
  (basicPrice u q s - D + exitPrice u e s g) / 2048

theorem Eligible.bound (h : Eligible L u e s z D g weight)
    (pos : 0 < Fintype.card L) (hz : z < 2049) (hs : s ≤ 45) (hg : g = true → s = 44) :
    ∑ l, weight l ≤ nonhead u (Fintype.card L) e s D g := by
  let extra := fun l => if l ∈ h.exits then delta (h.start l) (s-(h.turn l+1)) z else 0
  have core : ∀ l ∈ h.pool, weight l * 2048 - extra l ≤
      basicPrice u (Fintype.card L) s / Fintype.card L := by
    intro l hl
    dsimp only [extra]
    by_cases hx : l ∈ h.exits
    · rw [if_pos hx]
      exact (sub_le_sub (h.last l hx) le_rfl).trans (release_basic _ _ _ _ _ _ pos)
    rw [if_neg hx,sub_zero]
    rcases h.other l hl hx with ⟨w,hw,hf⟩ | ⟨a,d,hr⟩
    · exact hf.trans (fresh_le hw hz pos s)
    exact hr.trans (release_basic a d z _ u s pos)
  have base := basic_sum h.pool (fun l => weight l * 2048 - extra l) D
    (basicPrice u (Fintype.card L) s) (by exact_mod_cast pos) (le_max_left _ _) h.distinct core
  have exits : ∑ l ∈ h.pool, extra l ≤ (exitPrice u e s g : ℚ) := by
    dsimp only [extra]
    rw [← sum_filter,show h.pool.filter (· ∈ h.exits) = h.exits by
      ext l
      rw [mem_filter]
      exact and_iff_right_of_imp fun hl => h.subset hl]
    exact exit_sum hs hg h.exits h.turn h.start h.active h.limit
  have eq : ∑ l ∈ h.pool, weight l = ∑ l, weight l :=
    sum_subset (subset_univ _) fun l _ hl => h.zero l hl
  rw [sum_sub_distrib,← sum_mul,eq] at base
  rw [nonhead,le_div_iff₀ (by norm_num)]
  exact (sub_le_iff_le_add.mp base).trans (add_le_add le_rfl exits)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local

/-! RetainedContact2752 §§3–6. Freeze a matching before assigning
labels. Gather all compatible terms for that matching, then apply
the root sweep once and retain the sink product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local
open Finset Contacts.RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {S L : Type} [Fintype L] {ok : S → Prop}

/-- A fixed tail includes the special case of a single prescribed
bit with numerator 1024. A nonhead uses its own last-record tests. -/
inductive Charge (L : Type) [Fintype L] (f : L → ℚ) (p : ℚ) : Prop
  | head (tail : L) (wrong : ∀ l, l ≠ tail → f l = 0) (right : f tail ≤ p)
  | openSite (u e s z D : ℕ) (g : Bool) (h : Eligible L u e s z D g f)
      (pos : 0 < Fintype.card L) (hz : z < 2049) (hs : s ≤ 45) (hg : g = true → s = 44)
      (paid : nonhead u (Fintype.card L) e s D g ≤ p)

def layer (next : S → L → S) (f : S → L → ℚ) (p : ℚ) (p0 : 0 ≤ p)
    (nn : ∀ s, ok s → ∀ l, 0 ≤ f s l)
    (move : ∀ s, ok s → ∀ l, f s l ≠ 0 → ok (next s l))
    (check : ∀ s, ok s → Charge L (f s) p) : Layer S L ok where
  next := next
  weight := f
  nn := nn
  advance := move
  price := p
  nonneg := p0
  localSum s hs := by
    cases check s hs with
    | head tail wrong right =>
      rw [sum_eq_single tail]
      · exact right
      · exact fun l _ h => wrong l h
      · simp
    | openSite _ _ _ _ _ _ h pos hz ht hg paid =>
      exact (h.bound pos hz ht hg).trans paid

variable {ι ρ A : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype A]

def ofMatching (c : HistoryCost) (β H : ℚ)
    (M : Model ι ρ) (I : Finset ρ) (b : ι → ℚ)
    (matchOf : A → ρ → Conf ι) (valid : ∀ a, M.ok I (matchOf a))
    (coeff : A → ℚ) (nn : ∀ a, 0 ≤ coeff a)
    (steps : A → List (Layer S L ok)) (init : A → S) (start : ∀ a, ok (init a))
    (scale fees sinks : ℚ) (scale0 : 0 ≤ scale) (fees0 : 0 ≤ fees)
    (localPrice : ∀ m, M.ok I m →
      ∑ a with matchOf a = m, coeff a * ((steps a).map Layer.price).prod ≤
        scale * M.weight I b m)
    (roots : M.total I b ≤ fees * sinks)
    (paid : fees * (scale * sinks) = c.tape β H) : Schedule c β H where
  S := S
  L := L
  ok := ok
  M := A
  coeff := coeff
  nn := nn
  list := steps
  init := init
  start := start
  fee := fun _ => fees
  mass := fun i => if i = 0 then scale * M.total I b else scale * sinks
  n := 1
  nnFee _ _ := fees0
  initial := by
    have map : ∀ a ∈ univ, matchOf a ∈ univ.filter (M.ok I) :=
      fun a _ => mem_filter.mpr ⟨mem_univ _,valid a⟩
    simp only [if_true,Model.total,mul_sum]
    rw [← sum_fiberwise_of_maps_to map]
    exact sum_le_sum fun m hm => localPrice m (mem_filter.mp hm).2
  eliminate i hi := by
    have eq : i = 0 := by omega
    subst i
    simp only [if_true,Nat.zero_add,one_ne_zero,if_false]
    exact (mul_le_mul_of_nonneg_left roots scale0).trans_eq (by ring)
  tariff := by simpa using paid

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Local
