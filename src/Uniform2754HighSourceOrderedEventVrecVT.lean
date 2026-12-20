import Uniform2754HighSourceOrderedEventVrecV
/-!
`setrecV` cut at a level `T` (rabatelr-1, CH47; ruling 1008Z).  NOT BUILT here (imports VrecV, about 6,100 modules);
replay on Bram's Mac.  Checked against the verbatim mock of `setrecV` (std axioms).  No `sorry`.  Additive.

In block `m` the cut is `T = 4m + 10`: below it no helper holds two leaf cells of the block (`no_chain_tapes`,
`...NoChain.lean`), so `hone` and `hcls` hold with one background rate.  This file states the recursion for any `T`
and asks `hcls` and `hone` only for `t < T`; it uses neither the no-chain lemma nor the cross-block pin rows.

* `VrecVT q r roots W n t Y` : `VrecV` with base `W Y` at the level `t + n = T` (the frontier `Y ∪ roots T`).
* `setrecVT` : `BoxIH (Cls t Y) (all of Y ∪ roots t OpenJ (46 - t) at t, all later roots OpenJ) (VrecVT n t Y)` for
  `t + n = T`, from `hbase` (the frontier priced by `W`) and the V-first leaf at each level `t < T`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local instance] cellDecEq

/-- The V-first price cut at a level `T`: `W Y` prices the frontier `Y ∪ roots T`. -/
def VrecVT (q : ℚ) (r : ℕ → ℚ) (roots : ℕ → Finset Site) (W : Finset Site → ℚ) :
    ℕ → ℕ → Finset Site → ℚ
  | 0, _, Y => W Y
  | n + 1, t, Y => ∑ A ∈ (kids (Y ∪ roots t)).powerset,
      (q * r t) ^ (outPar (Y ∪ roots t) A).card * VrecVT q r roots W n (t + 1) (kids (Y ∪ roots t) \ A)

theorem VrecVT_nonneg (q : ℚ) (hq : 0 ≤ q) (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (roots : ℕ → Finset Site) (W : Finset Site → ℚ) (hW : ∀ Y, 0 ≤ W Y) :
    ∀ n t Y, 0 ≤ VrecVT q r roots W n t Y := by
  intro n
  induction n with
  | zero => intro t Y; exact hW Y
  | succ n ih =>
    intro t Y
    exact Finset.sum_nonneg fun A _ =>
      mul_nonneg (pow_nonneg (mul_nonneg hq (hr t)) _) (ih _ _)

/-- `setrecV` cut at the level `T <= 46`.  The open nodes of date `t` are `Joined` to the leaves (depth `46 - t`), as
in `setrecV`; the levels `t < T` are priced by the V-first leaf, and the frontier at `T` by the supplied `hbase`.
`hcls` and `hone` are asked only below `T` (ruling 1008Z: in block `m`, `T = 4m + 10`, where no helper holds two cells). -/
theorem setrecVT (k : Fin 3) {q : ℕ} (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (roots : ℕ → Finset Site) (T : ℕ) (hT : T ≤ 46)
    (Cls : ℕ → Finset Site → (Fin q → Ticket → Prop) → Prop)
    (W : Finset Site → ℚ) (hW : ∀ Y, 0 ≤ W Y)
    (hbase : ∀ Y, BoxIH (Cls T Y) (fun b : Bucket q =>
        (∀ x ∈ Y ∪ roots T, OpenJ k b (46 - T) T x) ∧ FutV k roots b (T + 1)) (fun _ => W Y))
    (hcls : ∀ t Y H, t < T → Cls t Y H → ∀ A, A ⊆ kids (Y ∪ roots t) →
      ∀ f : ((outPar (Y ∪ roots t) A).image (Contacts.Cell.vis t)) → Fin q,
        Cls (t + 1) (kids (Y ∪ roots t) \ A) (fun i y => H i y ∧
          ∀ κ : ((outPar (Y ∪ roots t) A).image (Contacts.Cell.vis t)), f κ = i → heldBy k y κ.1))
    (hone : ∀ t Y H, t < T → Cls t Y H → ∀ (i : Fin q) (A : Finset Site), A ⊆ kids (Y ∪ roots t) →
      ∀ v ∈ outPar (Y ∪ roots t) A,
        probability (fun y => H i y ∧ heldBy k y (Contacts.Cell.vis t v)) ≤ probability (H i) * r t) :
    ∀ (n t : ℕ) (Y : Finset Site), t + n = T →
      BoxIH (Cls t Y) (fun b : Bucket q =>
          (∀ x ∈ Y ∪ roots t, OpenJ k b (46 - t) t x) ∧ FutV k roots b (t + 1))
        (fun _ => VrecVT (q : ℚ) r roots W n t Y) := by
  have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  intro n
  induction n with
  | zero =>
    intro t Y ht
    have hTt : t = T := by omega
    subst hTt
    exact hbase Y
  | succ n ih =>
    intro t Y ht H hH
    have htT : t < T := by omega
    set Z := Y ∪ roots t with hZ
    set K := kids Z with hK
    have e46 : 46 - t = (46 - (t + 1)) + 1 := by omega
    have hjoin : ∀ (A : Finset Site) (b : Bucket q),
        ((∀ x ∈ K \ A ∪ roots (t + 1), OpenJ k b (46 - (t + 1)) (t + 1) x) ∧ FutV k roots b (t + 1 + 1)) ↔
          ((∀ c ∈ K \ A, OpenJ k b (46 - (t + 1)) (t + 1) c) ∧ FutV k roots b (t + 1)) := by
      intro A b
      rw [FutV_succ k roots b (t + 1) (by omega)]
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
          ((∀ x ∈ Z, OpenJ k b (46 - t) t x) ∧ FutV k roots b (t + 1))) ≤
        ∑ A : ↥K.powerset, probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ (outPar Z A.1).image (Contacts.Cell.vis t), cell.holds (Event.tapes k b)) ∧
            ((∀ c ∈ K \ A.1, OpenJ k b (46 - (t + 1)) (t + 1) c) ∧ FutV k roots b (t + 1)))) := by
      refine prob_le_sum _ _ ?_
      rintro b ⟨hb, hj, hf⟩
      have hunv : ∀ x ∈ Z, ¬ Visited (Event.tapes k b) t x := fun x hx => (hj x hx).2
      refine ⟨⟨K.filter (fun c => Sent (Event.tapes k b) t c ∨ Visited (Event.tapes k b) (t + 1) c), by
        rw [Finset.mem_powerset]; exact Finset.filter_subset _ _⟩, hb, ?_, ?_, hf⟩
      · intro cell hc
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨-, hvZ, c, hcA, bw, hwc⟩ := Finset.mem_filter.mp hv
        obtain ⟨hcK, hcl⟩ := Finset.mem_filter.mp hcA
        obtain ⟨z, hz, bz, hzc⟩ := (mem_kids Z c).mp hcK
        exact closed_outside (Event.tapes k b) t Z hunv hz hzc hcl hvZ hwc
      · intro c hc
        obtain ⟨hcK, hcA⟩ := Finset.mem_sdiff.mp hc
        refine ⟨?_, fun hv => hcA (Finset.mem_filter.mpr ⟨hcK, Or.inr hv⟩)⟩
        have hjZ : ∀ x ∈ Z, Joined (Event.tapes k b) ((46 - (t + 1)) + 1) t x := by
          intro x hx
          rw [← e46]
          exact (hj x hx).1
        have h1 := (ev_succ (Event.tapes k b) (46 - (t + 1)) t Z).mp hjZ c hcK
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd (Finset.mem_filter.mpr ⟨hcK, Or.inl h1⟩) hcA
    have hterm : ∀ A : ↥K.powerset, probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ (outPar Z A.1).image (Contacts.Cell.vis t), cell.holds (Event.tapes k b)) ∧
            ((∀ c ∈ K \ A.1, OpenJ k b (46 - (t + 1)) (t + 1) c) ∧ FutV k roots b (t + 1)))) ≤
        probability (history H) * (((q : ℚ) * r t) ^ (outPar Z A.1).card *
          VrecVT (q : ℚ) r roots W n (t + 1) (K \ A.1)) := by
      intro A
      have hA : A.1 ⊆ K := Finset.mem_powerset.mp A.2
      have hnext := boxIH_congr (ih (t + 1) (K \ A.1) (by omega)) (fun b => hjoin A.1 b)
      have key := dedupe_cells_union_sub k (Cls (t + 1) (K \ A.1)) _
        (VrecVT (q : ℚ) r roots W n (t + 1) (K \ A.1))
        (VrecVT_nonneg (q : ℚ) hq r hr roots W hW n (t + 1) _)
        hnext H ((outPar Z A.1).image (Contacts.Cell.vis t)) r
        (fun f => hcls t Y H htT hH A.1 hA f)
        (fun i S' hS' => leaf_image_on k H i r t (hr t) (Contacts.Cell.vis t) (fun _ => rfl)
          (fun y s s' h h' => vis_unique k y t s s' h h') (outPar Z A.1)
          (hone t Y H htT hH i A.1 hA) S' hS')
      rwa [prod_vis] at key
    calc probability (fun b : Bucket q => history H b ∧
          ((∀ x ∈ Z, OpenJ k b (46 - t) t x) ∧ FutV k roots b (t + 1)))
        ≤ ∑ A : ↥K.powerset, probability (history H) * (((q : ℚ) * r t) ^ (outPar Z A.1).card *
            VrecVT (q : ℚ) r roots W n (t + 1) (K \ A.1)) :=
          le_trans hmain (Finset.sum_le_sum fun A _ => hterm A)
      _ = probability (history H) * VrecVT (q : ℚ) r roots W (n + 1) t Y := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_coe_sort K.powerset
            (fun A => ((q : ℚ) * r t) ^ (outPar Z A).card * VrecVT (q : ℚ) r roots W n (t + 1) (K \ A))

#print axioms setrecVT
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
