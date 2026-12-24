import Uniform2754CallsSearch
import Uniform2754ChainServiceNewU4
import Uniform2754ChainServiceNewU5
import Uniform2754ChainServiceNewU6
namespace Uniform2753.Service.Fee.Owner
open Uniform2754 Uniform2754.Owner Finset BigOperators ShrincsGolfCandidate.Match Alias29.SearchCost
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 100000
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] [Nonempty V]
section
variable {π : V → N} {res : ∀ b, N → Fin (2 ^ b)}
theorem complete {J : Jn} {A : List ℕ} {k : ℕ} {t : Shp} {acc : V → Bool}
    (chk : rtU 18446798701602677371 rate J A A = true)
    (hc : t.cap = J.C) (hk : 2 ≤ k) (hp : Cert π res t k A)
    (hb : Bal fun v => res J.b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) = (J.B : ℝ) / Tt)
    {i n hard : ℕ} (hi : 4 ≤ i ∧ i ≤ 6) (hd : hard ≤ 82234) (hn : n < 2^16)
    (ok : (J.R + 2^40 + 1)*10^10 ≤ pwL 18446798701602677371 16 n * 11867019031) :
    Weighted.offered π res ftsWeight acc z (.join J.b 722181 t t) (k+1) +
      Shortage.bill (2^i) * z^(722181+hard) ≤ (11867019031:ℝ)/10^10 * z^n := by
  have he := Weighted.offered_rt (C:=722181) chk z1 zS_rate.2 zHi hx hb
    (l:=t) (r:=t) rfl hc.le hp.1.1 hp.1.1
    (show ftsWeight k = 1 by simp [ftsWeight,not_lt.mpr hk]) hp.2.2 hp.2.2
  have hcharge : 722181 + hard ≤ charge i := by
    rw [charge,if_neg (by omega)]
    exact (Nat.add_le_add_left hd _).trans (by decide)
  have hp' : Shortage.bill (2^i) ≤ (rare i : ℝ) := by
    refine (Offer.old_allowance i hi).trans ?_
    unfold rare
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have lo := rare_bound (i:=i) (by omega) (by omega) hcharge hp'
  exact (add_le_add he lo).trans (root_pay (zero_le_one.trans z1) zS_rate.2 hn
    (R:=J.R) (m:=M) (by simpa only [M,Nat.add_assoc] using ok))


end
variable (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool)
    (bal : ∀ b ≤ 9, Bal fun v => res b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) =
        ((2^24 / 131 * 3277622706240811086687925888731159 : ℕ) : ℝ) / Tt)

include hx bal in
theorem price4 :
    Weighted.offered π res ftsWeight acc z shape4 6 +
      Shortage.bill (2^4) * z^(722181+56890) ≤ (11867019031:ℝ)/10^10 * z^30989 := by
  have h0 := bal 0 (by decide)
  have a4 := start (π:=π) (res:=res) owners4
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a3 := nextLevel (b:=8) (C:=616) rfl (by decide) a4 (bal 8 (by decide)) Uniform2754.U4.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) Uniform2754.U4.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) Uniform2754.U4.lev1
  exact complete (i:=4) (hard:=56890) (n:=30989) Uniform2753.Service.Fee.U4.root rfl (by decide) a1
    (bal 7 (by decide)) hx (by decide) (by decide) (by decide) Uniform2753.Service.Fee.U4.fee
#print axioms price4
include hx bal in
theorem price5 :
    Weighted.offered π res ftsWeight acc z shape5 7 +
      Shortage.bill (2^5) * z^(722181+63258) ≤ (11867019031:ℝ)/10^10 * z^34475 := by
  have h0 := bal 0 (by decide)
  have a5 := start (π:=π) (res:=res) owners5
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a4 := nextLevel (b:=8) (C:=274) rfl (by decide) a5 (bal 8 (by decide)) Uniform2754.U5.lev4
  have a3 := nextLevel (b:=4) (C:=162) rfl (by decide) a4 (bal 4 (by decide)) Uniform2754.U5.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) Uniform2754.U5.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) Uniform2754.U5.lev1
  exact complete (i:=5) (hard:=63258) (n:=34475) Uniform2753.Service.Fee.U5.root rfl (by decide) a1
    (bal 7 (by decide)) hx (by decide) (by decide) (by decide) Uniform2753.Service.Fee.U5.fee
#print axioms price5
include hx bal in
theorem price6 :
    Weighted.offered π res ftsWeight acc z shape6 8 +
      Shortage.bill (2^6) * z^(722181+82234) ≤ (11867019031:ℝ)/10^10 * z^45337 := by
  have h0 := bal 0 (by decide)
  have a6 := start (π:=π) (res:=res) owners6
    ⟨h0,⟨h0,trivial,trivial⟩,⟨h0,trivial,trivial⟩⟩
  have a5 := nextLevel (b:=8) (C:=211) rfl (by decide) a6 (bal 8 (by decide)) Uniform2754.U6.lev5
  have a4 := nextLevel (b:=4) (C:=77) rfl (by decide) a5 (bal 4 (by decide)) Uniform2754.U6.lev4
  have a3 := nextLevel (b:=4) (C:=162) rfl (by decide) a4 (bal 4 (by decide)) Uniform2754.U6.lev3
  have a2 := nextLevel (b:=9) (C:=1183) rfl (by decide) a3 (bal 9 (by decide)) Uniform2754.U6.lev2
  have a1 := nextLevel (b:=9) (C:=2319) rfl (by decide) a2 (bal 9 (by decide)) Uniform2754.U6.lev1
  exact complete (i:=6) (hard:=82234) (n:=45337) Uniform2753.Service.Fee.U6.root rfl (by decide) a1
    (bal 7 (by decide)) hx (by decide) (by decide) (by decide) Uniform2753.Service.Fee.U6.fee
#print axioms price6
end
end Uniform2753.Service.Fee.Owner
