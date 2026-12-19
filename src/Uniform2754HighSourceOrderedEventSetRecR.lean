import Uniform2754HighSourceOrderedEventSetRec
import Uniform2754HighSourceOrderedEventCoverChain
/-!
The set recursion with roots entering at later dates (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`roots : ℕ → Finset Site` gives the sites of the roots required at each date (the sibling roots of the target path).  `FutRoots roots b t` : every root of every date `s`, `t <= s <= 46`, is `Joined` to the leaves.
`VrecR q r roots n t Y` : the exact price of the event 'all of `Y ∪ roots t` Joined at `t`, and all later roots Joined':
* `VrecR 0 t Y = (q r t)^|Y ∪ roots t|`,
* `VrecR (n+1) t Y = sum over A subset of kids Z of (q r t)^|A| * VrecR n (t+1) (kids Z \ A)`, `Z = Y ∪ roots t`.
`setrecR` : `BoxIH (Cls t) (all of Y ∪ roots t Joined n at t, and FutRoots (t+1)) (VrecR n t Y)` for `t + n = 46`.  From `dedupe_cells_union`; the later roots are carried in the event `R`, exactly as the next level; no geometry.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local instance] cellDecEq

/-- All roots of all dates `s` with `t <= s <= 46` are Joined to the leaves. -/
def FutRoots (k : Fin 3) {q : ℕ} (roots : ℕ → Finset Site) (b : Bucket q) (t : ℕ) : Prop :=
  ∀ s, t ≤ s → s ≤ 46 → ∀ x ∈ roots s, Joined (Event.tapes k b) (46 - s) s x

theorem Fut_succ (k : Fin 3) {q : ℕ} (roots : ℕ → Finset Site) (b : Bucket q) (t : ℕ)
    (ht : t ≤ 46) :
    FutRoots k roots b t ↔
      (∀ x ∈ roots t, Joined (Event.tapes k b) (46 - t) t x) ∧ FutRoots k roots b (t + 1) := by
  constructor
  · intro h
    exact ⟨fun x hx => h t le_rfl ht x hx, fun s hs hs46 x hx => h s (by omega) hs46 x hx⟩
  · rintro ⟨h1, h2⟩ s hs hs46 x hx
    rcases hs.eq_or_lt with h | h
    · subst h
      exact h1 x hx
    · exact h2 s h hs46 x hx

theorem Fut_nil (k : Fin 3) {q : ℕ} (roots : ℕ → Finset Site) (b : Bucket q) (t : ℕ)
    (ht : 46 < t) : FutRoots k roots b t := by
  intro s hs hs46
  omega

/-- The exact price with roots entering at later dates. -/
def VrecR (q : ℚ) (r : ℕ → ℚ) (roots : ℕ → Finset Site) : ℕ → ℕ → Finset Site → ℚ
  | 0, t, Y => (q * r t) ^ (Y ∪ roots t).card
  | n + 1, t, Y => ∑ A ∈ (kids (Y ∪ roots t)).powerset,
      (q * r t) ^ A.card * VrecR q r roots n (t + 1) (kids (Y ∪ roots t) \ A)

theorem VrecR_nonneg (q : ℚ) (hq : 0 ≤ q) (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (roots : ℕ → Finset Site) : ∀ n t Y, 0 ≤ VrecR q r roots n t Y := by
  intro n
  induction n with
  | zero => intro t Y; exact pow_nonneg (mul_nonneg hq (hr t)) _
  | succ n ih =>
    intro t Y
    exact Finset.sum_nonneg fun A _ =>
      mul_nonneg (pow_nonneg (mul_nonneg hq (hr t)) _) (ih _ _)

theorem setrecR (k : Fin 3) {q : ℕ} (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (roots : ℕ → Finset Site)
    (Cls : ℕ → (Fin q → Ticket → Prop) → Prop)
    (hcls : ∀ t H, Cls t H → ∀ (S : Finset Contacts.Cell) (f : S → Fin q),
      Cls (t + 1) (fun i y => H i y ∧ ∀ κ : S, f κ = i → heldBy k y κ.1))
    (hleaf : ∀ t H, Cls t H → ∀ (i : Fin q) (S : Finset Contacts.Cell),
      probability (fun y => H i y ∧ ∀ cell ∈ S, heldBy k y cell) ≤
        probability (H i) * ∏ cell ∈ S, r cell.date) :
    ∀ (n t : ℕ) (Y : Finset Site), t + n = 46 →
      BoxIH (Cls t) (fun b : Bucket q =>
          (∀ x ∈ Y ∪ roots t, Joined (Event.tapes k b) n t x) ∧ FutRoots k roots b (t + 1))
        (fun _ => VrecR (q : ℚ) r roots n t Y) := by
  have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  intro n
  induction n with
  | zero =>
    intro t Y ht H hH
    have h46 : t = 46 := by omega
    subst h46
    have hn : BoxIH (fun _ : Fin q → Ticket → Prop => True) (fun _ : Bucket q => True)
        (fun _ => (1 : ℚ)) := by
      intro H' _
      show probability (fun b : Bucket q => history H' b ∧ True) ≤ probability (history H') * 1
      rw [mul_one]
      exact le_of_eq (prob_congr fun b => (and_true _).to_iff)
    have key := dedupe_cells_union k (fun _ => True) (fun _ => True) 1 (by norm_num) hn H
      ((Y ∪ roots 46).image (Contacts.Cell.vis 46)) r (fun f => trivial) (hleaf 46 H hH)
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
    intro t Y ht H hH
    set Z := Y ∪ roots t with hZ
    set K := kids Z with hK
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
      have hnext := boxIH_congr (ih (t + 1) (K \ A.1) (by omega)) (fun b => hjoin A.1 b)
      have key := dedupe_cells_union k (Cls (t + 1)) _
        (VrecR (q : ℚ) r roots n (t + 1) (K \ A.1))
        (VrecR_nonneg (q : ℚ) hq r hr roots n (t + 1) _)
        hnext H (A.1.image (Contacts.Cell.sent t)) r
        (fun f => hcls t H hH _ f) (hleaf t H hH)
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

#print axioms setrecR
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
