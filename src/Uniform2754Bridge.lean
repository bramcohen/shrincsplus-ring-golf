import Uniform2754Owner
import Uniform2754Offer

/- The top offer and all intermediate levels of the independent model.
   No fallback lists at the two weighted layers. -/
namespace Uniform2754.Owner
open ShrincsGolfCandidate.Match Alias29.SearchCost Finset BigOperators
noncomputable section
set_option maxHeartbeats 1800000
abbrev z := Alias29.Signing.rate 3744996
theorem z1 : 1 ≤ z := zR_one _
theorem zHi : z * S ≤ rate := zS_rate.1

variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)}
def Cert (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (t : Shp) (k : ℕ) (A : List ℕ) :=
  Tb A ∧ t.cap < A.length ∧ Weighted.Bound π res ftsWeight z t k A

theorem start {u : ℕ} {A : List ℕ} (ha : ownerRow u = A)
    (h : BalAt π res (ownerShape u)) : Cert π res (ownerShape u) 2 A := by
  subst A
  exact owner_bd z1 zHi u h

theorem nextLevel {b n k C : ℕ} {t : Shp} {A vs : List ℕ}
    (hc : t.cap = C) (hk : 2 ≤ k) (hp : Cert π res t k A)
    (hb : Bal fun v => res b (π v))
    (ev : lev rate b C A A vs = true ∧ n < (full 200 vs).length) :
    Cert π res (.join b n t t) (k+1) (full 200 vs) := by
  obtain ⟨a,lt,w⟩ := hp
  obtain ⟨⟨la,ld⟩,mono,head,bo⟩ := full_ok z1 zHi a.1 a.1 a.2 a.2 ev.1
  refine ⟨⟨mono,head⟩,ev.2,fun j hj => ?_⟩
  have h := Weighted.join_bound π res ftsWeight z1 b n k j t t hb rfl a.1 a.1 lt lt w w
  rw [hc, show ftsWeight k = 1 by simp [ftsWeight,not_lt.mpr hk],pow_one] at h
  exact h.trans (bo j (lt_of_le_of_lt hj ev.2))

theorem finish {J : Jn} {A : List ℕ} {k : ℕ} {t : Shp} {acc : V → Bool}
    (chk : rtU 18446798701602677371 rate J A A = true)
    (hc : t.cap = J.C) (hk : 2 ≤ k) (hp : Cert π res t k A)
    (hb : Bal fun v => res J.b (π v))
    (hx : (𝔼 v, if acc v then (1 : ℝ) else 0) = (J.B : ℝ) / Tt)
    {i n hard : ℕ} (hi : 4 ≤ i ∧ i ≤ 6) (hd : hard ≤ 82234) (hn : n < 2^16)
    (ok : (J.R + 2^40 + 1)*10^10 ≤ pwL 18446798701602677371 16 n * 11938438556) :
    Weighted.offered π res ftsWeight acc z (.join J.b 722181 t t) (k+1) +
      Shortage.bill (2^i) * z^(722181+hard) ≤ (11938438556:ℝ)/10^10 * z^n := by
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
end Uniform2754.Owner
