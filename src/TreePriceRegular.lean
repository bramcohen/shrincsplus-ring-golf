import TreePrice2752

/-! The regular lower trees HT0 and HT2 have eight balanced levels
above an all-match join on two lists of length eight. The two copies
of a child sample have separate coordinates in each parent product. -/

namespace Uniform2752.TreeCost.Regular
open Trees Sample BigOperators
open JoinTails (moduli widths)
open ShortCost (rate rate_bounds)
set_option autoImplicit false

private def bottom := full (.leaf 8) 64

private def forced : Tape bottom := ((fun _ => 0, fun _ => 0), (), ())

private theorem charged : ∀ i : Fin 3, ∀ d : Fin 8, 1 < (moduli i).get d := by decide

private def shape (i : Fin 3) : List (Fin 8) → Shape
  | [] => bottom
  | d :: ds => level (shape i ds) ((moduli i).get d) ((widths i).get d.castSucc)

private def draw (i : Fin 3) (N : ℕ) : (ds : List (Fin 8)) → Sample (shape i ds)
  | [] => fixed (p := bottom) forced
  | d :: ds =>
    let x := draw i N ds
    x.pair x N _ ((widths i).get d.castSucc) (charged i d)

/-- These types check the two complete shapes, including the full joins. -/
def ht0Sample (N : ℕ) : Sample ht0 := draw 0 N [0,1,2,3,4,5,6,7]
def ht2Sample (N : ℕ) : Sample ht2 := draw 2 N [0,1,2,3,4,5,6,7]

private theorem start (i : Fin 3) (N k a : ℕ) (low : bound bottom k ≤ a) :
    (draw i N []).Upper (tiers k a 16) := by
  intro t ht
  change 𝔼 _ : Unit, rate ^ calls bottom t forced ≤ rate ^ tiers k a 16 t
  rw [Fintype.expect_const]
  apply pow_le_pow_right₀ rate_bounds.1
  unfold tiers
  split
  · exact (calls_le bottom ‹t ≤ k› forced).trans low
  · exact (calls_le bottom ht forced).trans (by change bound bottom 64 ≤ 16; decide +kernel)

variable {i : Fin 3} {ds : List (Fin 8)} {N k a b : ℕ}

/-- Check two endpoints of a parent price from the child's two tiers. -/
private theorem step (hN : 2^119 ≤ N) (h : (draw i N ds).Upper (tiers k a b))
    (d : Fin 8) (cut lo hi : ℕ)
    (checks :
      let reads := (shape i ds).out + (shape i ds).out
      let price := JoinPrice.Raw.price ((moduli i).get d) reads
        (JoinPrice.bill (tiers k a b) (tiers k a b))
      a ≤ b ∧ reads ≤ 2^15 ∧ reads + b + b < 300000 ∧
        price cut ≤ lo ∧ price ((widths i).get d.castSucc) ≤ hi) :
    (draw i N (d :: ds)).Upper (tiers cut lo hi) := by
  obtain ⟨sorted, short, room, ends⟩ := checks
  have hm : Monotone (tiers k a b) := tiers_mono sorted
  have bill : JoinPrice.bill (tiers k a b) (tiers k a b) ((shape i ds).out + (shape i ds).out) -
      JoinPrice.bill (tiers k a b) (tiers k a b) 0 < 300000 := by
    unfold JoinPrice.bill tiers
    split_ifs <;> omega
  have row := h.pair h hN i d ((widths i).get d.castSucc) (charged i d) rfl short hm hm bill
  exact row.tiers (JoinPrice.Raw.price_mono (charged i d) _ _) ends.1 ends.2

/-- At the root it suffices to charge all reads and both child prices. -/
private theorem root (hN : 2^119 ≤ N) (h : (draw i N ds).Upper (tiers k a b))
    (sorted : a ≤ b) :
    (draw i N (0 :: ds)).Upper (fun _ => (shape i ds).out + (shape i ds).out + b + b) := by
  have c : (draw i N ds).Upper (fun _ => b) := h.cap (tiers_mono sorted)
    (by unfold tiers; split <;> omega)
  exact c.capped c hN ((widths i).get 0) (charged i 0) rfl

set_option maxRecDepth 4096 in
theorem limits : bound ht0 ht0.out = 95406 ∧ bound ht2 ht2.out = 101064 := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem ht0_price (hN : 2^119 ≤ N) : (ht0Sample N).Upper (fun _ => 76684) := by
  have a := start 0 N 33 12 (by decide +kernel)
  have b := step hN a 7 48 87 108 (by decide +kernel)
  have c := step hN b 6 100 263 285 (by decide +kernel)
  have d := step hN c 5 247 716 746 (by decide +kernel)
  have e := step hN d 4 398 1906 1950 (by decide +kernel)
  have f := step hN e 3 1137 4604 4677 (by decide +kernel)
  have g := step hN f 2 2357 11470 11523 (by decide +kernel)
  have h := step hN g 1 0 27731 27731 (by decide +kernel)
  exact root hN h le_rfl

set_option maxRecDepth 12000 in
theorem ht2_price (hN : 2^119 ≤ N) : (ht2Sample N).Upper (fun _ => 78090) := by
  have a := start 2 N 30 11 (by decide +kernel)
  have b := step hN a 7 66 73 90 (by decide +kernel)
  have c := step hN b 6 101 272 318 (by decide +kernel)
  have d := step hN c 5 243 734 773 (by decide +kernel)
  have e := step hN d 4 406 1932 1976 (by decide +kernel)
  have f := step hN e 3 1143 4654 4708 (by decide +kernel)
  have g := step hN f 2 2398 11588 11653 (by decide +kernel)
  have h := step hN g 1 0 28057 28057 (by decide +kernel)
  exact root hN h le_rfl

#print axioms limits
#print axioms ht0_price
#print axioms ht2_price
end Uniform2752.TreeCost.Regular
