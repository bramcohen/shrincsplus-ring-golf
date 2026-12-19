import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.Count
/-!
The one dimensional gas of runs (danieljperry-c1).  DRAFT, checked standalone (not built in the chain).  No `sorry`.
Additive, new names.  No blanket Mathlib import.

Sites in chain order; `avail : List Bool` says which sites are available (kid values).  A configuration occupies a subset of
the available sites; an occupied site costs `kap`, and a site that starts a run (its predecessor is not occupied) costs
`u` more (`u = w * Lam`: the price of a run times its potential).  `Zrun u kap l prev` is the partition function of the
remaining sites `l` given whether the previous site is occupied.
`Zrun_le` : if `kap < lam`, `lam - kap <= 1`, `1 <= lam` and `u * kap <= (lam - 1) * (lam - kap)` (`lam` at or above the
growth root of the gas), then `Zrun l false <= lam^(number of available sites)` and
`(lam - kap) * Zrun l true <= lam^(number of available sites)`.
Use: date-dependent potential `Phi_s(S) = prod over runs of Lam * kap_s^length`, `kap_s = lam(kap_(s+1))`; the kid set of `S`
has `|S| + #runs` sites, so the next slice costs at most `lam^(|S| + #runs) <= Phi_s(S)` once `lam <= kap_s` and `lam <= Lam`.
Numerics (Amine, real rates, Lam = 4): `kap_40 = 1.2397, .., kap_10 = 4.0480`; the inequality holds with ratio <= 0.10.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-- The partition function of the run gas on the remaining sites. -/
def Zrun (u kap : ℚ) : List Bool → Bool → ℚ
  | [], _ => 1
  | a :: l, prev => Zrun u kap l false +
      (if a then (if prev then kap else u * kap) * Zrun u kap l true else 0)

theorem Zrun_nonneg {u kap : ℚ} (hu : 0 ≤ u) (hk : 0 ≤ kap) :
    ∀ (l : List Bool) (prev : Bool), 0 ≤ Zrun u kap l prev := by
  intro l
  induction l with
  | nil => intro prev; simp [Zrun]
  | cons a l ih =>
    intro prev
    simp only [Zrun]
    have h1 := ih false
    have h2 := ih true
    split_ifs <;> positivity

theorem Zrun_le {u kap lam : ℚ} (hu : 0 ≤ u) (hk : 0 ≤ kap) (hkl : kap < lam) (hl1 : lam - kap ≤ 1)
    (h1 : 1 ≤ lam) (hroot : u * kap ≤ (lam - 1) * (lam - kap)) :
    ∀ l : List Bool, Zrun u kap l false ≤ lam ^ l.count true ∧
      (lam - kap) * Zrun u kap l true ≤ lam ^ l.count true := by
  intro l
  induction l with
  | nil =>
    refine ⟨by simp [Zrun], ?_⟩
    simp only [Zrun, List.count_nil, pow_zero, mul_one]
    exact hl1
  | cons a l ih =>
    obtain ⟨hE, hO⟩ := ih
    have hd : 0 < lam - kap := by linarith
    have hEn := Zrun_nonneg hu hk l false
    have hOn := Zrun_nonneg hu hk l true
    have hp : 0 ≤ lam ^ l.count true := by positivity
    cases a with
    | false =>
      simp only [Zrun, Bool.false_eq_true, if_false, add_zero]
      have hc : (false :: l).count true = l.count true := by simp
      rw [hc]
      refine ⟨hE, ?_⟩
      nlinarith
    | true =>
      simp only [Zrun, if_true, Bool.false_eq_true, if_false]
      have hc : (true :: l).count true = l.count true + 1 := by simp
      rw [hc, pow_succ]
      constructor
      · -- E' = E + u kap O,  (lam - kap) u kap O <= u kap lam^n,  u kap <= (lam-1)(lam-kap)
        have h2 : u * kap * ((lam - kap) * Zrun u kap l true) ≤ u * kap * lam ^ l.count true :=
          mul_le_mul_of_nonneg_left hO (mul_nonneg hu hk)
        have h3 : (lam - kap) * (u * kap * Zrun u kap l true) ≤
            (lam - 1) * (lam - kap) * lam ^ l.count true := by
          have := mul_le_mul_of_nonneg_right hroot hp
          nlinarith
        have h4 : u * kap * Zrun u kap l true ≤ (lam - 1) * lam ^ l.count true := by
          have h5 : (lam - kap) * (u * kap * Zrun u kap l true) ≤
              (lam - kap) * ((lam - 1) * lam ^ l.count true) := by nlinarith
          exact le_of_mul_le_mul_left h5 hd
        nlinarith
      · -- (lam - kap) O' = (lam - kap) E + kap (lam - kap) O <= (lam - kap) lam^n + kap lam^n
        have h2 : kap * ((lam - kap) * Zrun u kap l true) ≤ kap * lam ^ l.count true :=
          mul_le_mul_of_nonneg_left hO hk
        have h3 : (lam - kap) * Zrun u kap l false ≤ (lam - kap) * lam ^ l.count true :=
          mul_le_mul_of_nonneg_left hE hd.le
        nlinarith

#print axioms Zrun_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
