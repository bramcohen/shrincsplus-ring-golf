import Uniform2754HighSourceOrderedEventLeafDateRec
import Uniform2754HighSourceOrderedEventHoneBlock
/-!
`hone` for the pending class at the early dates (rabatelr-1, CH47).  NOT BUILT here (imports SetRecR, about 6,100
modules); replay on Bram's Mac.  No `sorry`.  Additive.

* `DescF o d` : the descendants of the site `o` at depth `d` (`DescF o (d+1) = kids (DescF o d)`); `InTree o cell` : the
  cell's site is in `DescF o` at its depth (`vis t s` at `t`, `sent t s` at `t + 1`).
* `roots_desc` : roots of the model's shape (`roots 0 = ∅`, `roots (a+1) ⊆ {sibling of the target path at a + 1}`,
  the same shape the E1 lemmas assume) lie in `DescF (start of the target) t`.  Proved, not supplied per date.
* `setrecR_tree` : `setrecR_one` with the invariant `Y ⊆ DescF o t` carried by the recursion (kids preserve it, the
  roots satisfy it by `roots_desc`) and `hone` asked only for cells `InTree o`.  The top call has `Y = ∅`.
* `hone_pending` : for a slot `Hi` whose helpers are off the target's site at date 0, and a date with
  `width k * 2^(t+1) <= 2049` (this contains the range `width k * 2^t <= 1024` where `frate = 0`), every cell
  `InTree` of date `t` has `P(Hi and heldBy cell) = 0`, so `hone` holds with any rate `r >= 0`, in particular `0`.
  Geometry: `HoneBlock` (the start of a path is readable from its site below the wrap).

Named input, not proved here: `hoff : ∀ y, Hi y → ¬ onS k x y 0` for a pending slot.  It is the statement that the
slot's helper is of type `b` (never on the site; by `wide_zero_arr` off at 0 is the same as off at every date of the
range).  It is discharged where the class `Cls t` is instantiated: the `b` status of the slot at its boundary.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local instance] cellDecEq

/-- The descendants of `o` at depth `d`. -/
def DescF (o : Site) : ℕ → Finset Site
  | 0 => {o}
  | d + 1 => kids (DescF o d)

theorem kids_mono {Y Y' : Finset Site} (h : Y ⊆ Y') : kids Y ⊆ kids Y' := by
  intro c hc
  obtain ⟨x, hx, b, rfl⟩ := (mem_kids Y c).mp hc
  exact (mem_kids Y' _).mpr ⟨x, h hx, b, rfl⟩

theorem step_mem_desc {o x : Site} {d : ℕ} (hx : x ∈ DescF o d) (b : Bool) :
    step x b ∈ DescF o (d + 1) :=
  (mem_kids (DescF o d) (step x b)).mpr ⟨x, hx, b, rfl⟩

theorem path_desc (p : Contacts.Path) : ∀ d, p.site d ∈ DescF (p.site 0) d := by
  intro d
  induction d with
  | zero => exact Finset.mem_singleton_self _
  | succ d ih =>
    rw [p.follows d]
    exact step_mem_desc ih (p.dir d)

theorem roots_desc (p : Contacts.Path) (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {step (p.site a) (!p.dir a)}) :
    ∀ t, roots t ⊆ DescF (p.site 0) t := by
  intro t
  cases t with
  | zero => rw [hr0]; exact Finset.empty_subset _
  | succ a =>
    intro s hs
    rw [Finset.mem_singleton.mp (hrr a hs)]
    exact step_mem_desc (path_desc p a) _

theorem desc_blk (o : Site) (w : ℕ) (ho : o.val < w) :
    ∀ d, w * 2 ^ d ≤ 2049 → ∀ s ∈ DescF o d, Blk o.val d s := by
  intro d
  induction d with
  | zero =>
    intro _ s hs
    have e : s = o := Finset.mem_singleton.mp hs
    subst e
    constructor <;> simp
  | succ d ih =>
    intro hw s hs
    have hpow : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ d)
    obtain ⟨x, hx, b, rfl⟩ := (mem_kids (DescF o d) s).mp hs
    exact blk_step (ih (le_trans (Nat.mul_le_mul_left w hpow) hw) x hx)
      (le_trans (Nat.mul_le_mul_right _ ho) hw) b

/-- The cell's site is a descendant of `o` at its depth. -/
def InTree (o : Site) : Contacts.Cell → Prop
  | .vis t s => s ∈ DescF o t
  | .sent t s => s ∈ DescF o (t + 1)

/-- `leaf_image` with the one-cell bound asked only for the sites of `Z`. -/
theorem leaf_image_on (k : Fin 3) {q : ℕ} (H : Fin q → Ticket → Prop) (i : Fin q) (r : ℕ → ℚ)
    (u : ℕ) (hr : 0 ≤ r u) (mk : Site → Contacts.Cell) (hmk : ∀ s, (mk s).date = u)
    (huniq : ∀ y s s', heldBy k y (mk s) → heldBy k y (mk s') → mk s = mk s')
    (Z : Finset Site)
    (hone : ∀ s ∈ Z, probability (fun y => H i y ∧ heldBy k y (mk s)) ≤ probability (H i) * r u)
    (S' : Finset Contacts.Cell) (hS' : S' ⊆ Z.image mk) :
    probability (fun y => H i y ∧ ∀ cell ∈ S', heldBy k y cell) ≤
      probability (H i) * ∏ cell ∈ S', r cell.date := by
  have hmem : ∀ c ∈ S', ∃ s, c = mk s := fun c hc => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (hS' hc)
    exact ⟨s, rfl⟩
  refine leaf_of_unique (H i) (fun c y => heldBy k y c) Contacts.Cell.date r u hr S' ?_ ?_ ?_
  · intro c hc
    obtain ⟨s, rfl⟩ := hmem c hc
    exact hmk s
  · intro y c hc c' hc' h h'
    obtain ⟨s, rfl⟩ := hmem c hc
    obtain ⟨s', rfl⟩ := hmem c' hc'
    exact huniq y s s' h h'
  · intro c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hS' hc)
    exact hone s hs

set_option maxRecDepth 8192 in
theorem setrecR_tree (k : Fin 3) {q : ℕ} (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (roots : ℕ → Finset Site) (p : Contacts.Path) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {step (p.site a) (!p.dir a)})
    (Cls : ℕ → (Fin q → Ticket → Prop) → Prop)
    (hcls : ∀ t H, Cls t H → ∀ (S : Finset Contacts.Cell) (f : S → Fin q),
      Cls (t + 1) (fun i y => H i y ∧ ∀ κ : S, f κ = i → heldBy k y κ.1))
    (hone : ∀ t H, Cls t H → ∀ (i : Fin q) (cell : Contacts.Cell), cell.date = t →
      InTree (p.site 0) cell → probability (fun y => H i y ∧ heldBy k y cell) ≤ probability (H i) * r t) :
    ∀ (n t : ℕ) (Y : Finset Site), t + n = 46 → Y ⊆ DescF (p.site 0) t →
      BoxIH (Cls t) (fun b : Bucket q =>
          (∀ x ∈ Y ∪ roots t, Joined (Event.tapes k b) n t x) ∧ FutRoots k roots b (t + 1))
        (fun _ => VrecR (q : ℚ) r roots n t Y) := by
  have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  intro n
  induction n with
  | zero =>
    intro t Y ht hY H hH
    have h46 : t = 46 := by omega
    subst h46
    have hn : BoxIH (fun _ : Fin q → Ticket → Prop => True) (fun _ : Bucket q => True)
        (fun _ => (1 : ℚ)) := by
      intro H' _
      show probability (fun b : Bucket q => history H' b ∧ True) ≤ probability (history H') * 1
      rw [mul_one]
      exact le_of_eq (prob_congr fun b => (and_true _).to_iff)
    have key := dedupe_cells_union_sub k (fun _ => True) (fun _ => True) 1 (by norm_num) hn H
      ((Y ∪ roots 46).image (Contacts.Cell.vis 46)) r (fun f => trivial)
      (fun i S' hS' => leaf_image_on k H i r 46 (hr 46) (Contacts.Cell.vis 46) (fun _ => rfl)
        (fun y s s' h h' => vis_unique k y 46 s s' h h') _
        (fun s hs => hone 46 H hH i (Contacts.Cell.vis 46 s) rfl
          (Finset.union_subset hY (roots_desc p roots hr0 hrr 46) hs)) S' hS')
    have hiff : ∀ b : Bucket q,
        ((∀ x ∈ Y ∪ roots 46, Joined (Event.tapes k b) 0 46 x) ∧ FutRoots k roots b (46 + 1)) ↔
        ((∀ cell ∈ (Y ∪ roots 46).image (Contacts.Cell.vis 46),
            cell.holds (Event.tapes k b)) ∧ True) := by
      intro b
      constructor
      · rintro ⟨h, _⟩
        refine ⟨fun cell hc => ?_, trivial⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
        exact h x hx
      · rintro ⟨h, _⟩
        exact ⟨fun x hx => h _ (Finset.mem_image_of_mem _ hx), Fut_nil k roots b _ (by omega)⟩
    calc probability (fun b : Bucket q => history H b ∧
          ((∀ x ∈ Y ∪ roots 46, Joined (Event.tapes k b) 0 46 x) ∧ FutRoots k roots b (46 + 1)))
        = probability (fun b : Bucket q => history H b ∧
            ((∀ cell ∈ (Y ∪ roots 46).image (Contacts.Cell.vis 46),
              cell.holds (Event.tapes k b)) ∧ True)) :=
          prob_congr fun b => and_congr_right fun _ => hiff b
      _ ≤ probability (history H) * ((∏ cell ∈ (Y ∪ roots 46).image (Contacts.Cell.vis 46),
            ((q : ℚ) * r cell.date)) * 1) := key
      _ = probability (history H) * VrecR (q : ℚ) r roots 0 46 Y := by
          rw [mul_one, prod_vis]
          rfl
  | succ n ih =>
    intro t Y ht hY H hH
    set Z := Y ∪ roots t with hZ
    set K := kids Z with hK
    have hKd : K ⊆ DescF (p.site 0) (t + 1) :=
      kids_mono (Finset.union_subset hY (roots_desc p roots hr0 hrr t))
    have e46 : 46 - (t + 1) = n := by omega
    have hjoin : ∀ (A : Finset Site) (b : Bucket q),
        (((∀ x ∈ K \ A ∪ roots (t + 1), Joined (Event.tapes k b) n (t + 1) x) ∧
            FutRoots k roots b (t + 1 + 1))) ↔
          ((∀ c ∈ K \ A, Joined (Event.tapes k b) n (t + 1) c) ∧ FutRoots k roots b (t + 1)) := by
      intro A b
      have hF := Fut_succ k roots b (t + 1) (by omega)
      rw [e46] at hF
      rw [hF]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun c hc => h1 c (Finset.mem_union_left _ hc),
          fun x hx => h1 x (Finset.mem_union_right _ hx), h2⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun x hx => ?_, h3⟩
        rcases Finset.mem_union.mp hx with h | h
        · exact h1 x h
        · exact h2 x h
    have hmain : probability (fun b : Bucket q => history H b ∧
          ((∀ x ∈ Z, Joined (Event.tapes k b) (n + 1) t x) ∧ FutRoots k roots b (t + 1))) ≤
        ∑ A : ↥K.powerset, probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ A.1.image (Contacts.Cell.sent t), cell.holds (Event.tapes k b)) ∧
            ((∀ c ∈ K \ A.1, Joined (Event.tapes k b) n (t + 1) c) ∧
              FutRoots k roots b (t + 1)))) := by
      refine prob_le_sum _ _ ?_
      rintro b ⟨hb, hj, hf⟩
      refine ⟨⟨K.filter (fun c => Sent (Event.tapes k b) t c), by
        rw [Finset.mem_powerset]; exact Finset.filter_subset _ _⟩, hb, ?_, ?_, hf⟩
      · intro cell hc
        obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hc
        exact (Finset.mem_filter.mp hc').2
      · intro c hc
        obtain ⟨hcK, hcA⟩ := Finset.mem_sdiff.mp hc
        have h1 := (ev_succ (Event.tapes k b) n t Z).mp hj c hcK
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd (Finset.mem_filter.mpr ⟨hcK, h1⟩) hcA
    have hterm : ∀ A : ↥K.powerset, probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ A.1.image (Contacts.Cell.sent t), cell.holds (Event.tapes k b)) ∧
            ((∀ c ∈ K \ A.1, Joined (Event.tapes k b) n (t + 1) c) ∧
              FutRoots k roots b (t + 1)))) ≤
        probability (history H) * (((q : ℚ) * r t) ^ A.1.card *
          VrecR (q : ℚ) r roots n (t + 1) (K \ A.1)) := by
      intro A
      have hnext := boxIH_congr (ih (t + 1) (K \ A.1) (by omega)
        (fun s hs => hKd (Finset.mem_sdiff.mp hs).1)) (fun b => hjoin A.1 b)
      have key := dedupe_cells_union_sub k (Cls (t + 1)) _
        (VrecR (q : ℚ) r roots n (t + 1) (K \ A.1))
        (VrecR_nonneg (q : ℚ) hq r hr roots n (t + 1) _)
        hnext H (A.1.image (Contacts.Cell.sent t)) r
        (fun f => hcls t H hH _ f)
        (fun i S' hS' => leaf_image_on k H i r t (hr t) (Contacts.Cell.sent t) (fun _ => rfl)
          (fun y s s' h h' => sent_unique k y t s s' h h') _
          (fun s hs => hone t H hH i (Contacts.Cell.sent t s) rfl (hKd (Finset.mem_powerset.mp A.2 hs))) S' hS')
      rwa [prod_sent] at key
    calc probability (fun b : Bucket q => history H b ∧
          ((∀ x ∈ Z, Joined (Event.tapes k b) (n + 1) t x) ∧ FutRoots k roots b (t + 1)))
        ≤ ∑ A : ↥K.powerset, probability (history H) * (((q : ℚ) * r t) ^ A.1.card *
            VrecR (q : ℚ) r roots n (t + 1) (K \ A.1)) :=
          le_trans hmain (Finset.sum_le_sum fun A _ => hterm A)
      _ = probability (history H) * VrecR (q : ℚ) r roots (n + 1) t Y := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_coe_sort K.powerset
            (fun A => ((q : ℚ) * r t) ^ A.card * VrecR (q : ℚ) r roots n (t + 1) (K \ A))

theorem hone_pending (k : Fin 3) (x : Ticket) (Hi : Ticket → Prop)
    (hoff : ∀ y, Hi y → ¬ onS k x y 0) (r : ℚ) (hr : 0 ≤ r) (t : ℕ)
    (hw : Event.width k * 2 ^ (t + 1) ≤ 2049) (cell : Contacts.Cell) (hdate : cell.date = t)
    (hin : InTree ((Event.path k x).site 0) cell) :
    probability (fun y => Hi y ∧ heldBy k y cell) ≤ probability Hi * r := by
  have hpow : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t)
  have hw' : Event.width k * 2 ^ t ≤ 2049 := le_trans (Nat.mul_le_mul_left _ hpow) hw
  have h0 : probability (fun y => Hi y ∧ heldBy k y cell) = 0 := by
    refine prob_zero _ fun y hy => ?_
    have ho : (Event.path k y).site 0 ≠ (Event.path k x).site 0 := hoff y hy.1
    have hh := hy.2
    cases cell with
    | vis t' s =>
      have e : t' = t := hdate
      rw [e] at hin hh
      exact off_blk_site k x y t hw' ho s
        (desc_blk _ (Event.width k) (owner_lt k x) t hw' s hin) hh
    | sent t' s =>
      have e : t' = t := hdate
      rw [e] at hin hh
      exact off_blk_step k x y t hw ho _ s
        (desc_blk _ (Event.width k) (owner_lt k x) (t + 1) hw s hin) hh
  rw [h0]
  exact mul_nonneg (probNN _) hr

#print axioms setrecR_tree
#print axioms hone_pending
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
