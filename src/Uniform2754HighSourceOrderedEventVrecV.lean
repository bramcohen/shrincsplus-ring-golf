import Uniform2754HighSourceOrderedEventHonePending
import Uniform2754HighSourceOrderedEventComb
/-!
The V-first set recursion (rabatelr-1, CH47; design in `...VrecSlots.md`, rulings 2215Z to 2253Z).  NOT BUILT here
(imports SetRecR, about 6,100 modules); replay on Bram's Mac.  No `sorry`.  Additive.

Open nodes are UNVISITED: `OpenJ x` is `Joined n t x` and not `Visited t x` (for a root this is the first disjunct of
not Direct).  A kid `c` of the open set `Z` that is closed at `t` (sent at `t` or visited at `t+1`) has a helper on its
other parent `w`, outside `Z` (`closed_outside`, Comb).  So the cells of a level are `vis t w` for `w` in `outPar Z A`,
the outside parents of the closed kids `A`, one Visited cell each, and a middle pair (two kids with one outside parent)
is one cell.

* `VrecV q r roots n t Y` : `VrecV 0 t Y = 1` if `Y ∪ roots t` is empty, else `0` (an open leaf would need `Visited 46`);
  `VrecV (n+1) t Y = sum over A ⊆ kids Z of (q r t)^|outPar Z A| * VrecV n (t+1) (kids Z \ A)`, `Z = Y ∪ roots t`.
* `setrecV` : `BoxIH (Cls t Y) (all of Y ∪ roots t OpenJ at t, all later roots OpenJ) (VrecV n t Y)` for `t + n = 46`.
  The class is indexed by the level's incoming set `Y`.  `hone` is asked only for the outside parents of that level, and
  `hcls` only for the grouped boxes of that level's cells.  The no-partner hypothesis belongs to the proof of `hcls` /
  `hone` for the real classes (ruling 2253Z), not here.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local instance] cellDecEq

/-- The outside parents of the kids in `A` of the open set `Z`. -/
def outPar (Z A : Finset Site) : Finset Site :=
  Finset.univ.filter fun w => w ∉ Z ∧ ∃ c ∈ A, ∃ b, step w b = c

/-- An open node: `Joined` and not visited at its date. -/
abbrev OpenJ (k : Fin 3) {q : ℕ} (b : Bucket q) (n t : ℕ) (x : Site) : Prop :=
  Joined (Event.tapes k b) n t x ∧ ¬ Visited (Event.tapes k b) t x

/-- Every root of every date `s`, `t <= s <= 46`, is an open node joined to the leaves. -/
def FutV (k : Fin 3) {q : ℕ} (roots : ℕ → Finset Site) (b : Bucket q) (t : ℕ) : Prop :=
  ∀ s, t ≤ s → s ≤ 46 → ∀ x ∈ roots s, OpenJ k b (46 - s) s x

theorem FutV_succ (k : Fin 3) {q : ℕ} (roots : ℕ → Finset Site) (b : Bucket q) (t : ℕ)
    (ht : t ≤ 46) :
    FutV k roots b t ↔
      (∀ x ∈ roots t, OpenJ k b (46 - t) t x) ∧ FutV k roots b (t + 1) := by
  constructor
  · intro h
    exact ⟨fun x hx => h t le_rfl ht x hx, fun s hs hs46 x hx => h s (by omega) hs46 x hx⟩
  · rintro ⟨h1, h2⟩ s hs hs46 x hx
    rcases hs.eq_or_lt with h | h
    · subst h
      exact h1 x hx
    · exact h2 s h hs46 x hx

theorem FutV_nil (k : Fin 3) {q : ℕ} (roots : ℕ → Finset Site) (b : Bucket q) (t : ℕ)
    (ht : 46 < t) : FutV k roots b t := by
  intro s hs hs46
  omega

/-- The V-first price. -/
def VrecV (q : ℚ) (r : ℕ → ℚ) (roots : ℕ → Finset Site) : ℕ → ℕ → Finset Site → ℚ
  | 0, t, Y => if Y ∪ roots t = ∅ then 1 else 0
  | n + 1, t, Y => ∑ A ∈ (kids (Y ∪ roots t)).powerset,
      (q * r t) ^ (outPar (Y ∪ roots t) A).card * VrecV q r roots n (t + 1) (kids (Y ∪ roots t) \ A)

theorem VrecV_nonneg (q : ℚ) (hq : 0 ≤ q) (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (roots : ℕ → Finset Site) : ∀ n t Y, 0 ≤ VrecV q r roots n t Y := by
  intro n
  induction n with
  | zero =>
    intro t Y
    show (0 : ℚ) ≤ if Y ∪ roots t = ∅ then 1 else 0
    split_ifs <;> norm_num
  | succ n ih =>
    intro t Y
    exact Finset.sum_nonneg fun A _ =>
      mul_nonneg (pow_nonneg (mul_nonneg hq (hr t)) _) (ih _ _)

theorem setrecV (k : Fin 3) {q : ℕ} (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (roots : ℕ → Finset Site)
    (Cls : ℕ → Finset Site → (Fin q → Ticket → Prop) → Prop)
    (hcls : ∀ t Y H, Cls t Y H → ∀ A, A ⊆ kids (Y ∪ roots t) →
      ∀ f : ((outPar (Y ∪ roots t) A).image (Contacts.Cell.vis t)) → Fin q,
        Cls (t + 1) (kids (Y ∪ roots t) \ A) (fun i y => H i y ∧
          ∀ κ : ((outPar (Y ∪ roots t) A).image (Contacts.Cell.vis t)), f κ = i → heldBy k y κ.1))
    (hone : ∀ t Y H, Cls t Y H → ∀ (i : Fin q) (A : Finset Site), A ⊆ kids (Y ∪ roots t) →
      ∀ v ∈ outPar (Y ∪ roots t) A,
        probability (fun y => H i y ∧ heldBy k y (Contacts.Cell.vis t v)) ≤ probability (H i) * r t) :
    ∀ (n t : ℕ) (Y : Finset Site), t + n = 46 →
      BoxIH (Cls t Y) (fun b : Bucket q =>
          (∀ x ∈ Y ∪ roots t, OpenJ k b n t x) ∧ FutV k roots b (t + 1))
        (fun _ => VrecV (q : ℚ) r roots n t Y) := by
  have hq : (0 : ℚ) ≤ q := Nat.cast_nonneg _
  intro n
  induction n with
  | zero =>
    intro t Y ht H hH
    have h46 : t = 46 := by omega
    subst h46
    show probability (fun b : Bucket q => history H b ∧
        ((∀ x ∈ Y ∪ roots 46, OpenJ k b 0 46 x) ∧ FutV k roots b (46 + 1))) ≤
      probability (history H) * VrecV (q : ℚ) r roots 0 46 Y
    by_cases hZ : Y ∪ roots 46 = ∅
    · have e : VrecV (q : ℚ) r roots 0 46 Y = 1 := by simp [VrecV, hZ]
      rw [e, mul_one]
      exact probMono fun b hb => hb.1
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hZ
      have e : VrecV (q : ℚ) r roots 0 46 Y = 0 := by simp [VrecV, hZ]
      rw [e, mul_zero]
      refine le_of_eq (prob_zero _ fun b hb => ?_)
      have hx' := hb.2.1 x hx
      exact hx'.2 hx'.1
  | succ n ih =>
    intro t Y ht H hH
    set Z := Y ∪ roots t with hZ
    set K := kids Z with hK
    have e46 : 46 - (t + 1) = n := by omega
    have hjoin : ∀ (A : Finset Site) (b : Bucket q),
        ((∀ x ∈ K \ A ∪ roots (t + 1), OpenJ k b n (t + 1) x) ∧ FutV k roots b (t + 1 + 1)) ↔
          ((∀ c ∈ K \ A, OpenJ k b n (t + 1) c) ∧ FutV k roots b (t + 1)) := by
      intro A b
      have hF := FutV_succ k roots b (t + 1) (by omega)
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
          ((∀ x ∈ Z, OpenJ k b (n + 1) t x) ∧ FutV k roots b (t + 1))) ≤
        ∑ A : ↥K.powerset, probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ (outPar Z A.1).image (Contacts.Cell.vis t), cell.holds (Event.tapes k b)) ∧
            ((∀ c ∈ K \ A.1, OpenJ k b n (t + 1) c) ∧ FutV k roots b (t + 1)))) := by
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
        have h1 := (ev_succ (Event.tapes k b) n t Z).mp (fun x hx => (hj x hx).1) c hcK
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd (Finset.mem_filter.mpr ⟨hcK, Or.inl h1⟩) hcA
    have hterm : ∀ A : ↥K.powerset, probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ (outPar Z A.1).image (Contacts.Cell.vis t), cell.holds (Event.tapes k b)) ∧
            ((∀ c ∈ K \ A.1, OpenJ k b n (t + 1) c) ∧ FutV k roots b (t + 1)))) ≤
        probability (history H) * (((q : ℚ) * r t) ^ (outPar Z A.1).card *
          VrecV (q : ℚ) r roots n (t + 1) (K \ A.1)) := by
      intro A
      have hA : A.1 ⊆ K := Finset.mem_powerset.mp A.2
      have hnext := boxIH_congr (ih (t + 1) (K \ A.1) (by omega)) (fun b => hjoin A.1 b)
      have key := dedupe_cells_union_sub k (Cls (t + 1) (K \ A.1)) _
        (VrecV (q : ℚ) r roots n (t + 1) (K \ A.1))
        (VrecV_nonneg (q : ℚ) hq r hr roots n (t + 1) _)
        hnext H ((outPar Z A.1).image (Contacts.Cell.vis t)) r
        (fun f => hcls t Y H hH A.1 hA f)
        (fun i S' hS' => leaf_image_on k H i r t (hr t) (Contacts.Cell.vis t) (fun _ => rfl)
          (fun y s s' h h' => vis_unique k y t s s' h h') (outPar Z A.1)
          (hone t Y H hH i A.1 hA) S' hS')
      rwa [prod_vis] at key
    calc probability (fun b : Bucket q => history H b ∧
          ((∀ x ∈ Z, OpenJ k b (n + 1) t x) ∧ FutV k roots b (t + 1)))
        ≤ ∑ A : ↥K.powerset, probability (history H) * (((q : ℚ) * r t) ^ (outPar Z A.1).card *
            VrecV (q : ℚ) r roots n (t + 1) (K \ A.1)) :=
          le_trans hmain (Finset.sum_le_sum fun A _ => hterm A)
      _ = probability (history H) * VrecV (q : ℚ) r roots (n + 1) t Y := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_coe_sort K.powerset
            (fun A => ((q : ℚ) * r t) ^ (outPar Z A).card * VrecV (q : ℚ) r roots n (t + 1) (K \ A))

#print axioms setrecV
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
