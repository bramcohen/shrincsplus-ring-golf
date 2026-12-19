import Uniform2754HighSourceOrderedEventCoverDedupe
/-!
The exact per-date set recursion (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

For a finite set `Y` of sites required at one date, `Joined (n+1) t x` for all `x in Y` is the same as: for every child `c` in `kids Y` (the image of `step` on `Y x Bool`), `c` is `Joined n (t+1)` or `Sent t c`.  Splitting over the set `A` of children closed by a `Sent` cell gives the exact price

* `Vrec q r 0 t Y = (q r t)^|Y|`,
* `Vrec q r (n+1) t Y = sum over A subset of kids Y of (q r t)^|A| * Vrec q r n (t+1) (kids Y \ A)`.

`setrec` : `BoxIH (Cls t) (all of Y Joined n at t) (Vrec n t Y)` for every `n t Y`, from `dedupe_cells_union` alone: the cells `sent t c`, `c in A`, are pairwise distinct since the sites are, so no geometry, depth or repeat bound is needed.  The comparison with the Catalan price is a separate matter (coincident children reduce `|kids Y|` below `2 |Y|`, from depth 11 on).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local instance] cellDecEq

/-- The children of a set of sites. -/
def kids (Y : Finset Site) : Finset Site :=
  (Y ×ˢ (Finset.univ : Finset Bool)).image fun z => step z.1 z.2

theorem mem_kids (Y : Finset Site) (c : Site) :
    c ∈ kids Y ↔ ∃ x ∈ Y, ∃ b : Bool, step x b = c := by
  unfold kids
  constructor
  · intro h
    obtain ⟨⟨x, b⟩, hz, rfl⟩ := Finset.mem_image.mp h
    exact ⟨x, (Finset.mem_product.mp hz).1, b, rfl⟩
  · rintro ⟨x, hx, b, rfl⟩
    exact Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩

/-- The exact price of a set of required sites, `n` levels above the leaves, at date `t`. -/
def Vrec (q : ℚ) (r : ℕ → ℚ) : ℕ → ℕ → Finset Site → ℚ
  | 0, t, Y => (q * r t) ^ Y.card
  | n + 1, t, Y => ∑ A ∈ (kids Y).powerset,
      (q * r t) ^ A.card * Vrec q r n (t + 1) (kids Y \ A)

theorem Vrec_nonneg (q : ℚ) (hq : 0 ≤ q) (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t) :
    ∀ n t Y, 0 ≤ Vrec q r n t Y := by
  intro n
  induction n with
  | zero => intro t Y; exact pow_nonneg (mul_nonneg hq (hr t)) _
  | succ n ih =>
    intro t Y
    exact Finset.sum_nonneg fun A _ =>
      mul_nonneg (pow_nonneg (mul_nonneg hq (hr t)) _) (ih _ _)

theorem ev_succ {Hh : Type} (p : Tapes Hh) (n t : ℕ) (Y : Finset Site) :
    (∀ x ∈ Y, Joined p (n + 1) t x) ↔
      ∀ c ∈ kids Y, Joined p n (t + 1) c ∨ Sent p t c := by
  constructor
  · intro h c hc
    obtain ⟨x, hx, b, rfl⟩ := (mem_kids Y c).mp hc
    exact h x hx b
  · intro h x hx b
    exact h _ ((mem_kids Y _).mpr ⟨x, hx, b, rfl⟩)

theorem prod_sent (q : ℚ) (r : ℕ → ℚ) (t : ℕ) (A : Finset Site) :
    ∏ cell ∈ A.image (Contacts.Cell.sent t), (q * r cell.date) = (q * r t) ^ A.card := by
  rw [Finset.prod_image (by intro x _ y _ h; simpa using h)]
  simp [Contacts.Cell.date, Finset.prod_const]

theorem prod_vis (q : ℚ) (r : ℕ → ℚ) (t : ℕ) (A : Finset Site) :
    ∏ cell ∈ A.image (Contacts.Cell.vis t), (q * r cell.date) = (q * r t) ^ A.card := by
  rw [Finset.prod_image (by intro x _ y _ h; simpa using h)]
  simp [Contacts.Cell.date, Finset.prod_const]

theorem setrec (k : Fin 3) {q : ℕ} (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (Cls : ℕ → (Fin q → Ticket → Prop) → Prop)
    (hcls : ∀ t H, Cls t H → ∀ (S : Finset Contacts.Cell) (f : S → Fin q),
      Cls (t + 1) (fun i y => H i y ∧ ∀ κ : S, f κ = i → heldBy k y κ.1))
    (hleaf : ∀ t H, Cls t H → ∀ (i : Fin q) (S : Finset Contacts.Cell),
      probability (fun y => H i y ∧ ∀ cell ∈ S, heldBy k y cell) ≤
        probability (H i) * ∏ cell ∈ S, r cell.date) :
    ∀ (n t : ℕ) (Y : Finset Site),
      BoxIH (Cls t) (fun b : Bucket q => ∀ x ∈ Y, Joined (Event.tapes k b) n t x)
        (fun _ => Vrec (q : ℚ) r n t Y) := by
  have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  intro n
  induction n with
  | zero =>
    intro t Y H hH
    have hn : BoxIH (fun _ : Fin q → Ticket → Prop => True) (fun _ : Bucket q => True)
        (fun _ => (1 : ℚ)) := by
      intro H' _
      show probability (fun b : Bucket q => history H' b ∧ True) ≤ probability (history H') * 1
      rw [mul_one]
      exact le_of_eq (prob_congr fun b => (and_true _).to_iff)
    have key := dedupe_cells_union k (fun _ => True) (fun _ => True) 1 (by norm_num) hn H
      (Y.image (Contacts.Cell.vis t)) r (fun f => trivial) (hleaf t H hH)
    have hiff : ∀ b : Bucket q, (∀ x ∈ Y, Joined (Event.tapes k b) 0 t x) ↔
        ((∀ cell ∈ Y.image (Contacts.Cell.vis t), cell.holds (Event.tapes k b)) ∧ True) := by
      intro b
      constructor
      · intro h
        refine ⟨fun cell hc => ?_, trivial⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
        exact h x hx
      · rintro ⟨h, _⟩ x hx
        exact h _ (Finset.mem_image_of_mem _ hx)
    calc probability (fun b : Bucket q => history H b ∧ ∀ x ∈ Y, Joined (Event.tapes k b) 0 t x)
        = probability (fun b : Bucket q => history H b ∧
            ((∀ cell ∈ Y.image (Contacts.Cell.vis t), cell.holds (Event.tapes k b)) ∧ True)) :=
          prob_congr fun b => and_congr_right fun _ => hiff b
      _ ≤ probability (history H) * ((∏ cell ∈ Y.image (Contacts.Cell.vis t),
            ((q : ℚ) * r cell.date)) * 1) := key
      _ = probability (history H) * Vrec (q : ℚ) r 0 t Y := by
          rw [mul_one, prod_vis]
          rfl
  | succ n ih =>
    intro t Y H hH
    set K := kids Y with hK
    have hmain : probability (fun b : Bucket q => history H b ∧
          ∀ x ∈ Y, Joined (Event.tapes k b) (n + 1) t x) ≤
        ∑ A : ↥K.powerset, probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ A.1.image (Contacts.Cell.sent t), cell.holds (Event.tapes k b)) ∧
            ∀ c ∈ K \ A.1, Joined (Event.tapes k b) n (t + 1) c)) := by
      refine prob_le_sum _ _ ?_
      rintro b ⟨hb, hj⟩
      refine ⟨⟨K.filter (fun c => Sent (Event.tapes k b) t c), by
        rw [Finset.mem_powerset]; exact Finset.filter_subset _ _⟩, hb, ?_, ?_⟩
      · intro cell hc
        obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hc
        exact (Finset.mem_filter.mp hc').2
      · intro c hc
        obtain ⟨hcK, hcA⟩ := Finset.mem_sdiff.mp hc
        have h1 := (ev_succ (Event.tapes k b) n t Y).mp hj c hcK
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd (Finset.mem_filter.mpr ⟨hcK, h1⟩) hcA
    have hterm : ∀ A : ↥K.powerset, probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ A.1.image (Contacts.Cell.sent t), cell.holds (Event.tapes k b)) ∧
            ∀ c ∈ K \ A.1, Joined (Event.tapes k b) n (t + 1) c)) ≤
        probability (history H) * (((q : ℚ) * r t) ^ A.1.card *
          Vrec (q : ℚ) r n (t + 1) (K \ A.1)) := by
      intro A
      have key := dedupe_cells_union k (Cls (t + 1))
        (fun b : Bucket q => ∀ c ∈ K \ A.1, Joined (Event.tapes k b) n (t + 1) c)
        (Vrec (q : ℚ) r n (t + 1) (K \ A.1)) (Vrec_nonneg (q : ℚ) hq r hr n (t + 1) _)
        (ih (t + 1) (K \ A.1)) H (A.1.image (Contacts.Cell.sent t)) r
        (fun f => hcls t H hH _ f) (hleaf t H hH)
      rwa [prod_sent] at key
    calc probability (fun b : Bucket q => history H b ∧
          ∀ x ∈ Y, Joined (Event.tapes k b) (n + 1) t x)
        ≤ ∑ A : ↥K.powerset, probability (history H) * (((q : ℚ) * r t) ^ A.1.card *
            Vrec (q : ℚ) r n (t + 1) (K \ A.1)) :=
          le_trans hmain (Finset.sum_le_sum fun A _ => hterm A)
      _ = probability (history H) * Vrec (q : ℚ) r (n + 1) t Y := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_coe_sort K.powerset
            (fun A => ((q : ℚ) * r t) ^ A.card * Vrec (q : ℚ) r n (t + 1) (K \ A))

#print axioms setrec
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
