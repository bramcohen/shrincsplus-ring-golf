import Uniform2754OrderedGapEnvelopeSum
import Uniform2754OrderedGapEnvelopeEntries
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
open Contacts Paths Batch Finset Prefix.Mixed Prefix.Mixed.Ending _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000

open _root_.Alias29

theorem bound_sum (b k x y : ℕ) (i out : Bool) (hx : x ≤ 24) (hy : y ≤ 24)
    (f : Mask → ℤ)
    (h : ∀ d, (16:ℤ)^4 * f d ≤
      ↑(if pending d=out then allowance b k x y (needMask i d) else 0)) :
    (∑ d, f d).toNat ≤ 8 * 16^(x+y) * denominator b (k+x+y) := by
  have e := sum_le_sum (s:=univ) (fun d _ => h d)
  rw [←mul_sum,←Nat.cast_sum] at e
  have w := e.trans (Int.ofNat_le.mpr (sum_allowance b k x y i out hx hy))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at w
  exact Int.toNat_le.mpr (le_of_mul_le_mul_left w (by decide))

theorem full_le (u b k x y : ℕ) (i out hit : Bool) (s : ℕ) (lim : k+x+y ≤ 24) :
    PairLite.Oriented.full u b k x y i out hit s ≤
    8 * 16^(x+y) * denominator b (k+x+y) := by
  unfold PairLite.Oriented.full
  split
  · rename_i hs
    rw [Suffix.digit_eq,Suffix.channel_eq,port_read _ _ _ _ _ _ _ _ _
      (port_small _ _ _ _ _ _ _ lim) hs]
    refine le_trans (b := portCode u b k i (out,hit) x y 1) ?_ ?_
    · simp only [port_encode,Radix.encode,one_pow,mul_one]
      exact single_le_sum (f:=fun j => flowNum u b k i (out,hit) j x y)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    rw [←Int.toNat_natCast (portCode _ _ _ _ _ _ _ _),←signed_port,signedPort]
    apply bound_sum b k x y i out (by omega) (by omega)
    intro d
    by_cases p : port i d=(out,hit)
    · have q : pending d=out := congrArg Prod.fst p
      rw [if_pos p,if_pos q]
      exact long_entry u b k x y _ d
    rw [if_neg p,mul_zero]
    exact Int.natCast_nonneg _
  exact Nat.zero_le _

theorem end_le (u : ℕ) (b : Fin 11) (c k x y : ℕ) (i : Bool)
    (hc : c < 4) (lim : k+x+y ≤ 24) :
    PairLite.Short.total u b.val c k x y i ≤
    8 * 16^(x+y) * denominator b.val (k+x+y) := by
  rw [←terminal_read b c u k x y i hc,shortTableInt]
  apply bound_sum b.val k x y i false (by omega) (by omega)
  intro d
  by_cases p : Forest.fits c d
  · have q : pending d=false := by
      have w : (3:Fin 4) ∉ d := by
        intro e
        have t : 3 < c := p 3 e
        omega
      simp [pending,w]
    rw [if_pos p,if_pos q]
    exact short_entry u b c k x y _ d hc
  rw [if_neg p,mul_zero]
  exact Int.natCast_nonneg _

#print axioms full_le
#print axioms end_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Capacity
