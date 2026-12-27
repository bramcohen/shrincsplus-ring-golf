import Uniform2752WalkGuardFeed
import Uniform2752WalkGuardCubeTerm
import Uniform2752WalkGuardDotBound
import Uniform2752WalkGuardFit
import Uniform2752WalkGuardMass

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §3.3 of the note Uniform2754WorkerThreeWalkGuard: the fee guard `Flow.enough` for every
required output row. For a setup `s`, a step `j` with `mass s j < 2^192`, the age pair `(a,b)` with
`1 ≤ a ≤ 2016`, `b ≤ 2a`, and a cube `M` obeying (2) at every `k ≤ 28`, every valid output row
`(l,i,g,F,G)` with `l ≤ 9` has `Flow.enough (Flow.sample (s.state j) s.q a b) (bounds M) l i g F G = true`
(`row_enough`). Each feed term times its packet bound is at most `2^192·P + 2^50·P` (`feed_term_le`:
`feed_le`, the row weight at most the mass, `cube_term` for `C·4^n·bound ≤ P`, `cube_term_one`,
`mult_le`); there are fewer than 100 terms, and `200·(2^192+2^50)·2^500 + 2^500 < 2^1024`. -/
namespace WarmCore.Intake.Light
open Token
set_option exponentiation.threshold 65536

theorem wsum_acc (W : Occupancy) (q k i g F G : Nat) :
    wsum W q k i g F G =
      accumulate (fun c => accumulate (fun C => W k i g c F G C) (min c 1+1))
        (q-(k+i+g)+1) := by
  simp only [wsum, acc_eq]

theorem choose_le_two_pow' (n k : Nat) : n.choose k ≤ 2^n := by
  by_cases hk : k ≤ n
  · have h : n.choose k ≤ ∑ m ∈ Finset.range (n+1), n.choose m :=
      Finset.single_le_sum (f := fun m => n.choose m) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : k < n+1))
    rw [Nat.sum_range_choose] at h
    exact h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem mult_le (G g t h : Nat) (hG : G + h ≤ 1) (hg : g ≤ 28) (ht : t ≤ 9) (hh : h ≤ t) :
    comb (G+h) h * 4^h * (comb (g+t-(G+h)) (t-h) * 2^(t-h)) ≤ 2^50 := by
  have c1 : comb (G+h) h ≤ 2 := by
    rw [comb_eq]
    exact Nat.le_trans (choose_le_two_pow' _ _)
      (Nat.le_trans (Nat.pow_le_pow_right (by omega) hG) (by decide))
  have c2 : 4^h ≤ 4 :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : h ≤ 1)) (by decide)
  have c3 : comb (g+t-(G+h)) (t-h) ≤ 2^37 := by
    rw [comb_eq]
    exact Nat.le_trans (choose_le_two_pow' _ _) (Nat.pow_le_pow_right (by omega) (by omega))
  have c4 : 2^(t-h) ≤ 2^9 := Nat.pow_le_pow_right (by omega) (by omega)
  calc comb (G+h) h * 4^h * (comb (g+t-(G+h)) (t-h) * 2^(t-h))
      ≤ 2 * 4 * (2^37 * 2^9) := Nat.mul_le_mul (Nat.mul_le_mul c1 c2) (Nat.mul_le_mul c3 c4)
    _ ≤ 2^50 := by decide

theorem feed_term_le (s : Setup) (j a b : Nat) (M : WarmCore.Cube) (hq : s.q ≤ 28)
    (ha : 1 ≤ a) (ha2 : a ≤ 2016) (hb : b ≤ 2*a) (hm : mass s j < 2^192)
    (hcube : ∀ k, k ≤ 28 → CubeAt M k)
    (l i g F G n t h : Nat) (hl : l ≤ 9) (hv : l + i + g ≤ s.q) (hF : F ≤ min i 1)
    (hG : G ≤ min g 1) (hn : n ≤ l) (ht : t ≤ n) (hh : h ≤ min t 1) :
    Intake.feed (Flow.sample (s.state j) s.q a b) l i g F G n t h * bounds M l n t ≤
      2^192 * 2^500 + 2^50 * 2^500 := by
  by_cases hc : 1 < G + h
  · unfold Intake.feed
    rw [if_pos hc]
    simp
  · have hval : l - n + i + (g + t) ≤ s.q := by omega
    have hfit : ¬ 1 < G + h →
        foldAge (s.state j) s.q a b 1 (l - n) i (g + t) F (G + h) < large := fun hc' =>
      fit_of_mass s j (l - n) i (g + t) F (G + h) a b hq hval hF (by omega) ha ha2 hb hm
    have hf := feed_le (s.state j) s.q a b l i g F G n t h ha (by omega) hn ht (by omega)
      (by omega) hval hfit
    have hw : wsum (s.state j) s.q (l - n) i (g + t) F (G + h) ≤ 2^192 := by
      rw [wsum_acc]
      have h1 := weights_le_gross (s.state j) s.q (l - n) i (g + t) F (G + h) hval hF (by omega)
      have h2 := gross_le_mass s j (l - n) (by omega)
      omega
    have hcb := cube_term M (l - n) n t (by omega) ht (hcube (l - n) (by omega))
    have e : l - n + n = l := Nat.sub_add_cancel hn
    rw [e] at hcb
    have hbd : bounds M l n t = Packet.bound (M l n t) l := rfl
    rw [hbd]
    have hone := cube_term_one M (l - n) n t (by omega) ht (by omega) (hcube (l - n) (by omega))
    rw [e] at hone
    have hch : (s.q - (l - n + i)).choose n ≤ (28 - (l - n)).choose n :=
      Nat.choose_le_choose n (by omega)
    have hq1 : (s.q - (l - n + i)).choose n * 4 ^ n * Packet.bound (M l n t) l ≤ 2^500 := by
      calc (s.q - (l - n + i)).choose n * 4 ^ n * Packet.bound (M l n t) l
          ≤ comb (28 - (l - n)) n * 4 ^ n * Packet.bound (M l n t) l := by
            rw [comb_eq]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch)
        _ ≤ 2^500 := hcb
    have hmult := mult_le G g t h (by omega) (by omega) (by omega) (by omega)
    have hA : wsum (s.state j) s.q (l - n) i (g + t) F (G + h) *
        ((s.q - (l - n + i)).choose n * 4 ^ n) * Packet.bound (M l n t) l ≤ 2^192 * 2^500 := by
      calc wsum (s.state j) s.q (l - n) i (g + t) F (G + h) *
            ((s.q - (l - n + i)).choose n * 4 ^ n) * Packet.bound (M l n t) l
          = wsum (s.state j) s.q (l - n) i (g + t) F (G + h) *
            ((s.q - (l - n + i)).choose n * 4 ^ n * Packet.bound (M l n t) l) := by ring
        _ ≤ 2^192 * 2^500 := Nat.mul_le_mul hw hq1
    have hB : comb (G + h) h * 4 ^ h * (comb (g + t - (G + h)) (t - h) * 2 ^ (t - h)) *
        Packet.bound (M l n t) l ≤ 2^50 * 2^500 := Nat.mul_le_mul hmult hone
    calc Intake.feed (Flow.sample (s.state j) s.q a b) l i g F G n t h * Packet.bound (M l n t) l
        ≤ (wsum (s.state j) s.q (l - n) i (g + t) F (G + h) *
            ((s.q - (l - n + i)).choose n * 4 ^ n) +
          comb (G + h) h * 4 ^ h * (comb (g + t - (G + h)) (t - h) * 2 ^ (t - h))) *
            Packet.bound (M l n t) l := Nat.mul_le_mul_right _ hf
      _ = wsum (s.state j) s.q (l - n) i (g + t) F (G + h) *
            ((s.q - (l - n + i)).choose n * 4 ^ n) * Packet.bound (M l n t) l +
          comb (G + h) h * 4 ^ h * (comb (g + t - (G + h)) (t - h) * 2 ^ (t - h)) *
            Packet.bound (M l n t) l := by ring
      _ ≤ 2^192 * 2^500 + 2^50 * 2^500 := Nat.add_le_add hA hB

theorem row_enough (s : Setup) (j a b : Nat) (M : WarmCore.Cube) (hq : s.q ≤ 28)
    (ha : 1 ≤ a) (ha2 : a ≤ 2016) (hb : b ≤ 2*a) (hm : mass s j < 2^192)
    (hcube : ∀ k, k ≤ 28 → CubeAt M k)
    (l i g F G : Nat) (hl : l ≤ 9) (hv : l + i + g ≤ s.q) (hF : F ≤ min i 1)
    (hG : G ≤ min g 1) :
    Flow.enough (Flow.sample (s.state j) s.q a b) (bounds M) l i g F G = true := by
  apply enough_of_dot
  have hent := dot_le_const l (Intake.entries (Flow.sample (s.state j) s.q a b) l i g F G)
      (bounds M l) (2 * (2^192 * 2^500 + 2^50 * 2^500)) (fun n hn t ht => by
    exact entries_mul_le _ l i g F G n t _ (2^192 * 2^500 + 2^50 * 2^500)
      (fun h' hh' => feed_term_le s j a b M hq ha ha2 hb hm hcube l i g F G n t h'
        hl hv hF hG hn ht hh'))
  have hl10 : l + 1 ≤ 10 := by omega
  have h10 : (l+1) * ((l+1) * (2 * (2^192 * 2^500 + 2^50 * 2^500))) ≤
      10 * (10 * (2 * (2^192 * 2^500 + 2^50 * 2^500))) :=
    Nat.mul_le_mul hl10 (Nat.mul_le_mul hl10 (Nat.le_refl _))
  have hnum : 10 * (10 * (2 * (2^192 * 2^500 + 2^50 * 2^500))) + 2^500 ≤ large := by
    unfold large
    decide +kernel
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hent h10) _) hnum

#print axioms wsum_acc
#print axioms mult_le
#print axioms feed_term_le
#print axioms row_enough
end WarmCore.Intake.Light
