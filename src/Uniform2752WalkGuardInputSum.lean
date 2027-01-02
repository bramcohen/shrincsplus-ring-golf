import Uniform2752WalkGuardBridge
import Uniform2752WalkGuardInputTerm
import Uniform2752WalkGuardCubeTerm
namespace WarmCore.Intake.Light
section
open Finset

theorem bridge_steps (q L : Nat) (hL : L ≤ q) (f : Nat × Nat × Nat → Nat) :
    ∑ n ∈ range (L + 1), ∑ t ∈ range (n + 1), ∑ h ∈ range (min t 1 + 1), f (n, t, h) =
      ∑ s ∈ (stepsAt q).filter (fun s => s.1 ≤ L), f s := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => (x.1, x.2.1, x.2.2))
    (fun y => ⟨y.1, y.2.1, y.2.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, t, h⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, stepsAt, Finset.mem_filter,
      Finset.mem_product] at hx ⊢
    omega
  · rintro ⟨n, t, h⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, stepsAt, Finset.mem_filter,
      Finset.mem_product] at hx ⊢
    omega
  · intro x _
    rfl
  · intro y _
    rfl
  · intro x _
    rfl
end
section
open Finset Token

def charge (V : Intake.Samples) (A : WarmCore.Cube)
    (y : (Nat × Nat × Nat × Nat × Nat) × (Nat × Nat × Nat)) : Nat :=
  if y.1.1 + y.2.1 ≤ 9 then
    comb y.1.2.2.2.2 y.2.2.2 * 4 ^ y.2.2.2 *
        (comb (y.1.2.2.1 - y.1.2.2.2.2) (y.2.2.1 - y.2.2.2) * 2 ^ (y.2.2.1 - y.2.2.2)) *
      V y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.1.2.2.2.2 (y.2.1 - y.2.2.1) *
      Packet.bound (A (y.1.1 + y.2.1) y.2.1 y.2.2.1) (y.1.1 + y.2.1)
  else 0

theorem dot_expand (V : Intake.Samples) (A : WarmCore.Cube) (l i g F G : Nat) :
    Intake.dot l (Intake.entries V l i g F G) (bounds A l) =
      ∑ n ∈ range (l + 1), ∑ t ∈ range (n + 1), ∑ h ∈ range (min t 1 + 1),
        Intake.feed V l i g F G n t h * Packet.bound (A l n t) l := by
  unfold Intake.dot Intake.entries bounds
  simp only [acc_eq, Finset.sum_mul]

theorem sum_prod_filter {α β : Type} (S : Finset α) (U : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (g : α → β → Nat) :
    ∑ a ∈ S, ∑ b ∈ U.filter (p a), g a b =
      ∑ x ∈ (S ×ˢ U).filter (fun x => p x.1 x.2), g x.1 x.2 := by
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_filter]

theorem out_sum_le (q : Nat) (V : Intake.Samples) (A : WarmCore.Cube) (hq : q ≤ 28) :
    ∑ o ∈ rowsAt q, (if o.1 ≤ 9 then
        Intake.dot o.1 (Intake.entries V o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2) (bounds A o.1)
      else 0) ≤
    ∑ y ∈ (rowsAt q ×ˢ stepsAt q).filter (fun y => y.1.1 + y.2.1 ≤ q), charge V A y := by
  refine Nat.le_trans ?_ (reindex_le q (fun ι s => charge V A (ι, s)))
  rw [← sum_prod_filter (rowsAt q) (stepsAt q)
    (fun o s => s.1 ≤ o.1 ∧ o.2.2.2.2 + s.2.2 ≤ 1)
    (fun o s => charge V A ((o.1 - s.1, o.2.1, o.2.2.1 + s.2.1, o.2.2.2.1, o.2.2.2.2 + s.2.2), s))]
  apply Finset.sum_le_sum
  rintro ⟨l, i, g, F, G⟩ ho
  have hlq : l ≤ q := by
    simp only [rowsAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ho
    omega
  by_cases hl : l ≤ 9
  · simp only [if_pos hl]
    rw [dot_expand]
    have hb := bridge_steps q l hlq
      (fun s => Intake.feed V l i g F G s.1 s.2.1 s.2.2 * Packet.bound (A l s.1 s.2.1) l)
    refine Nat.le_trans (Nat.le_of_eq hb) ?_
    refine Nat.le_trans (Nat.le_of_eq (Finset.sum_subset (s₁ := (stepsAt q).filter
        (fun s => s.1 ≤ l ∧ G + s.2.2 ≤ 1)) ?sub ?zero).symm) ?main
    case sub =>
      intro s hs
      simp only [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hs.2.1⟩
    case zero =>
      rintro ⟨n, t, h⟩ hs hn
      simp only [Finset.mem_filter] at hs hn
      have hc : 1 < G + h := by
        by_contra hc
        exact hn ⟨hs.1, hs.2, by omega⟩
      simp only [Intake.feed, if_pos hc, Nat.zero_mul]
    case main =>
      refine Nat.le_of_eq (Finset.sum_congr rfl ?_)
      rintro ⟨n, t, h⟩ hs
      simp only [Finset.mem_filter] at hs
      obtain ⟨_, h1, h2⟩ := hs
      have hc : ¬ 1 < G + h := by omega
      have e : l - n + n = l := by omega
      simp only [charge, Intake.feed, if_neg hc, e, if_pos hl]
  · simp only [if_neg hl]
    exact Nat.zero_le _
end
section
open Token

theorem cube_input (A : WarmCore.Cube) (q k i N : Nat) (hq : q ≤ 28) (hk : k + i ≤ q)
    (hN : N ≤ min 25 (28 - k) + 1) (h : CubeAt A k) :
    ∑ n ∈ Finset.range N, (q - (k + i)).choose n * 4 ^ n * packetSum A k n ≤ 2 ^ 500 := by
  unfold CubeAt cubeSum at h
  rw [acc_eq] at h
  simp only [comb_eq] at h
  refine Nat.le_trans ?_ h
  refine Nat.le_trans (Finset.sum_le_sum (g := fun n => (28 - k).choose n * 4 ^ n * packetSum A k n)
    ?_) ?_
  · intro n _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose n (by omega)))
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono hN)
end
section
open Finset Token

/-- The feed multipliers `∑_h C(G₀,h) 4^h C(g₀-G₀,t-h) 2^(t-h)` at step `t`. -/
def mulSum (G0 g0 t : Nat) : Nat :=
  accumulate (fun h => comb G0 h * 4 ^ h * (comb (g0 - G0) (t - h) * 2 ^ (t - h))) (min t 1 + 1)

theorem input_sum_le (W : Occupancy) (A : WarmCore.Cube) (q a b k i g0 F G0 : Nat) (hq : q ≤ 28)
    (hι : (k, i, g0, F, G0) ∈ rowsAt q) (ha : 1 ≤ a) (hb : b ≤ 4 * a)
    (hfit : foldAge W q a b 1 k i g0 F G0 < large) (hcube : CubeAt A k) :
    ∑ s ∈ (stepsAt q).filter (fun s => k + s.1 ≤ q),
        charge (Flow.sample W q a b) A ((k, i, g0, F, G0), s) ≤
      wsum W q k i g0 F G0 * 2 ^ 500 +
        ∑ n ∈ range (min (9 - k) (q - k) + 1), ∑ t ∈ range (n + 1),
          mulSum G0 g0 t * Packet.bound (A (k + n) n t) (k + n) := by
  simp only [rowsAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hι
  by_cases hk : k ≤ 9
  · have hLq : min (9 - k) (q - k) ≤ q := by omega
    have h1 : ∑ s ∈ (stepsAt q).filter (fun s => s.1 ≤ min (9 - k) (q - k)),
          charge (Flow.sample W q a b) A ((k, i, g0, F, G0), s) =
        ∑ s ∈ (stepsAt q).filter (fun s => k + s.1 ≤ q),
          charge (Flow.sample W q a b) A ((k, i, g0, F, G0), s) := by
      apply Finset.sum_subset
      · intro s hs
        simp only [Finset.mem_filter, stepsAt, Finset.mem_product, Finset.mem_range] at hs ⊢
        omega
      · rintro ⟨n, t, h⟩ hs hn
        simp only [Finset.mem_filter] at hs hn
        obtain ⟨hs1, hs2⟩ := hs
        have hn9 : ¬ k + n ≤ 9 := by
          intro h9
          exact hn ⟨hs1, by omega⟩
        simp only [charge, if_neg hn9]
    have hb2 := bridge_steps q (min (9 - k) (q - k)) hLq
      (fun s => charge (Flow.sample W q a b) A ((k, i, g0, F, G0), s))
    refine Nat.le_trans (Nat.le_of_eq (h1.symm.trans hb2.symm)) ?_
    have step : ∀ n, n < min (9 - k) (q - k) + 1 →
        ∑ t ∈ range (n + 1), ∑ h ∈ range (min t 1 + 1),
          charge (Flow.sample W q a b) A ((k, i, g0, F, G0), (n, t, h)) ≤
        wsum W q k i g0 F G0 * ((q - (k + i)).choose n * 4 ^ n * packetSum A k n) +
          ∑ t ∈ range (n + 1), mulSum G0 g0 t * Packet.bound (A (k + n) n t) (k + n) := by
      intro n hn
      have hn9 : k + n ≤ 9 := by omega
      have e := input_term W A q a b k i g0 F G0 n ha hι.2.2.2 hb hι.2.1 hfit
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans e (Nat.le_of_eq ?_))
      · apply Finset.sum_congr rfl
        intro t _
        simp only [charge, if_pos hn9, mulSum, acc_eq, Finset.sum_mul]
      · simp only [Nat.mul_assoc, mulSum]
    refine Nat.le_trans (Finset.sum_le_sum (fun n hn => step n (Finset.mem_range.mp hn))) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc := cube_input A q k i (min (9 - k) (q - k) + 1) hq (by omega) (by omega) hcube
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _
  · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
    apply Finset.sum_eq_zero
    rintro ⟨n, t, h⟩ _
    simp only [charge]
    rw [if_neg (by omega)]
end
end WarmCore.Intake.Light
