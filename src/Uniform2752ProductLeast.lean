import Uniform2752ProductItems

namespace Uniform2754.ChainDetailed.Product.Generated
open Uniform2754.ChainCompact
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

def sweep (f : Nat → ℚ) (r : Nat) : Nat → ℚ
  | 0 => 0
  | d+1 => max (f r) (sweep f (r+1) d)

def hull (f : Nat → ℚ) (r : Nat) := sweep f r (49-r)

def price (B : Offers) (j : Nat) (s : Mix.State) (V : Page) (r : Nat) :=
  stepSum V (j+1) r (B.payment j s) (B.items j s) / 2^68

def layers (B : Offers) (g : Mix.State → Nat → ℚ) : Nat → Page
  | 0 => fun _ s => hull (g s)
  | d+1 => fun j s => hull (price B j s (layers B g d))

def page (B : Offers) (g : Mix.State → Nat → ℚ) : Page :=
  fun j => layers B g (11-j) j

theorem sweep_pos (f : Nat → ℚ) (r d : Nat) : 0 ≤ sweep f r d := by
  induction d generalizing r with
  | zero => exact le_rfl
  | succ d ih => rw [sweep]; exact (ih _).trans (le_max_right _ _)

theorem unroll (f : Nat → ℚ) {r : Nat} (hr : r ≤ 48) :
    hull f r = max (f r) (hull f (r+1)) := by
  unfold hull
  rw [show 49-r = 49-(r+1)+1 by omega, sweep]

theorem hull_le (f v : Nat → ℚ) (pos : ∀ r ≤ 48, 0 ≤ v r)
    (anti : ∀ r < 48, v (r+1) ≤ v r) (h : ∀ r ≤ 48, f r ≤ v r)
    (r : Nat) (hr : r ≤ 48) : hull f r ≤ v r := by
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [unroll f le_rfl]
    exact max_le (h _ le_rfl) (pos _ le_rfl)
  | of_succ r hr ih =>
    rw [unroll f (by omega)]
    exact max_le (h _ (by omega)) (ih.trans (anti r hr))

theorem page_step (B : Offers) (g : Mix.State → Nat → ℚ)
    (j : Nat) (hj : j < 11) (s : Mix.State) :
    page B g j s = hull (price B j s (page B g)) := by
  unfold page
  rw [show 11-j = 11-(j+1)+1 by omega, layers]
  rfl

theorem page_hull (B : Offers) (g : Mix.State → Nat → ℚ)
    (j : Nat) (s : Mix.State) : ∃ f, page B g j s = hull f := by
  unfold page
  cases 11-j with
  | zero => exact ⟨g s,rfl⟩
  | succ d => exact ⟨price B j s (layers B g d),rfl⟩

theorem receipt (q u : Nat) :
    Receipt q (page (roundOffers (O q u)) (G q)) (roundOffers (O q u)) (G q) := by
  let B := roundOffers (O q u)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j _ s _ r _
    obtain ⟨f,hf⟩ := page_hull B (G q) j s
    change 0 ≤ page B (G q) j s r
    rw [hf]
    exact sweep_pos _ _ _
  · intro j _ s _ r hr
    obtain ⟨f,hf⟩ := page_hull B (G q) j s
    change page B (G q) j s (r+1) ≤ page B (G q) j s r
    rw [hf, unroll f (show r ≤ 48 by omega)]
    exact le_max_right _ _
  · intro j hj s hs it hit
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
    have h := (valid q u j hj s hs).2 x hx
    exact ⟨h.1.trans (Int.le_ceil _),h.2⟩
  · intro j hj s _ r hr
    unfold StepHolds
    rw [mul_comm]
    apply (div_le_iff₀ (by positivity : (0:ℚ) < 2^68)).mp
    change price B j s (page B (G q)) r ≤ page B (G q) j s r
    rw [page_step B _ j hj, unroll _ hr]
    exact le_max_left _ _
  · intro s _ r hr
    change G q s r ≤ hull (G q s) r
    rw [unroll _ hr]
    exact le_max_left _ _

theorem least {q : Nat} {V : Page} {B : Offers} {g : Mix.State → Nat → ℚ}
    (R : Receipt q V B g) (j : Nat) (hj : j ≤ 11) (s : Mix.State)
    (hs : Supported q j s) (r : Nat) (hr : r ≤ 48) :
    page B g j s r ≤ V j s r := by
  induction hj using Nat.decreasingInduction generalizing s r with
  | self =>
    change hull (g s) r ≤ V 11 s r
    exact hull_le _ _ (R.nz 11 le_rfl s hs) (R.anti 11 le_rfl s hs) (R.last s hs) r hr
  | of_succ j hj ih =>
    rw [page_step B g j hj]
    refine hull_le _ _ (R.nz j (by omega) s hs) (R.anti j (by omega) s hs) ?_ r hr
    intro t ht
    unfold price
    apply (div_le_iff₀ (by positivity : (0:ℚ) < 2^68)).mpr
    rw [mul_comm]
    have w := R.wt j hj s hs
    exact le_trans (stepSum_mono' (V := page B g) (W := V) (j+1) t _ _
      (fun a ha => (w a ha).1)
      (fun a ha p hp => ((w a ha).2 p hp).2)
      (fun a ha p hp l hl => ih p.1 ((w a ha).2 p hp).1 l hl)) (R.step j hj s hs t ht)

#print axioms sweep_pos
#print axioms unroll
#print axioms hull_le
#print axioms page_step
#print axioms page_hull
#print axioms receipt
#print axioms least
end
end Uniform2754.ChainDetailed.Product.Generated
