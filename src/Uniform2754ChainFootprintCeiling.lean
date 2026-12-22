import Uniform2754ChainFootprintJoint

/-! Bound the packing radix by the unrestricted count at the top point. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
open Finset _root_.Alias29 Sparse
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 52000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def Covered (u b L : ℕ) := ∀ n v m a,
  PairLite.gathered u b n v 1 1 L m a ≤
    ∑ k ∈ range (L+1), PairLite.freeAt u b k n v 1 m

def ceiling (u b d L : ℕ) (v : Bool) (m : PairLite.Mask) :=
  let t := FastRows.cap b + 1
  FastRows.radix b * term u b d v 1 m t t t t *
    geom (PairLite.center b 1 t t t t) L

def budget (u b d L : ℕ) (i : Bool) :=
  eight (fun a c r =>
    pay (i || a || c || r) (fun v => ceiling u b d L v (first i a c r)))

theorem mix_mono (d : ℕ) (f g : ℕ → ℕ) (h : ∀ e, f e ≤ g e) :
    mixN d f ≤ mixN d g :=
  sum_le_sum fun e _ => Nat.mul_le_mul_left _ (h e)

theorem freeShape (u b k : ℕ) (n : Bool → ℕ) (v : Bool) (m : PairLite.Mask) (t : ℕ) :
    PairLite.calcTerm u b k n v 1 m t t t t =
      PairLite.calcTerm u b 0 n v 1 m t t t t * PairLite.center b 1 t t t t ^ k := by
  simp only [PairLite.calcTerm,power_eq,pow_zero,one_mul]
  ac_rfl

theorem geometric (x m : ℕ) :
    geom x m = ∑ j ∈ range (m+1), x^j := by
  rw [geom_eq]
  induction m with
  | zero => simp [PairLite.series]
  | succ m ih =>
    rw [sum_range_succ',PairLite.series,ih,mul_sum]
    simp only [pow_succ',pow_zero]
    rw [add_comm]

theorem full (u b d L : ℕ) (v : Bool) (m : PairLite.Mask) :
    mixN d (fun e => ∑ k ∈ range (L+1), PairLite.freeAt u b k (split d e) v 1 m) =
      ceiling u b d L v m := by
  simp only [ceiling,PairLite.freeAt,geometric,←term_eq,mixN,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro e _
  rw [freeShape u b k]
  ac_rfl

theorem cost_le (u b d L : ℕ) (v : Bool) (m a : PairLite.Mask)
    (covered : Covered u b L) (h : Lifted u b 1 1 L) :
    mixGather u b d v 1 1 L m a ≤ ceiling u b d L v m := by
  rw [←mixGather_eq _ _ _ _ _ _ _ _ _ h,←full]
  exact mix_mono _ _ _ fun _ => covered _ _ _ _

theorem pay_le (y : Bool) (f g : Bool → ℕ) (h : ∀ v, f v ≤ g v) : pay y f ≤ pay y g := by
  cases y
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add (h false) (h true))
  · exact h false

theorem eight_le (f g : Bool → Bool → Bool → ℕ) (h : ∀ a c r, f a c r ≤ g a c r) :
    eight f ≤ eight g :=
  Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (h _ _ _) (h _ _ _)) (Nat.add_le_add (h _ _ _) (h _ _ _)))
    (Nat.add_le_add (Nat.add_le_add (h _ _ _) (h _ _ _)) (Nat.add_le_add (h _ _ _) (h _ _ _)))

theorem bounded (u b d L : ℕ) (i o : Bool) (covered : Covered u b L) (h : Lifted u b 1 1 L) :
    pooled u b d 1 1 L i o ≤ budget u b d L i := by
  apply eight_le
  intro a c r
  apply pay_le
  intro v
  exact cost_le _ _ _ _ _ _ _ covered h

def boundPair (u b N d : ℕ) (i o : Bool) :=
  let R := budget u b d (N-d) i + 1
  (R,fast u b d R (R^(N+1)) (N-d) i o)

theorem boundPair_eq (A : Deck) (N u b d k s : ℕ) (i o : Bool)
    (rows : Rows A N u b)
    (lifted : ∀ R T, Lifted u b R T (N-d)) (thin : ∀ R T, Thin u b R T (N-d))
    (covered : Covered u b (N-d)) (hk : k+d ≤ N) (hs : s ≤ k+d) :
    read N k s (boundPair u b N d i o).1 (boundPair u b N d i o).2 =
      Blend.combine A N k d i o s := by
  have conv (R T) := pooled_grid A N u b d R T i o rows (by omega) (lifted R T) (thin R T)
  have lim := bounded u b d (N-d) i o covered (lifted 1 1)
  rw [conv] at lim
  simp only [boundPair,fast_eq u b d _ _ _ i o (lifted _ _),conv]
  exact grid_read N d (fun k s => Blend.combine A N k d i o s) k s _ hk hs (Nat.lt_succ_of_le lim)

#print axioms boundPair_eq

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
