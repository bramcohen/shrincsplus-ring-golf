import HeavyColumnSite2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {I : Type} [Fintype I] [DecidableEq I] {c n : ℕ} (k : Fin 3)
  (e : Names c n ↪ I) (x : Site) (d : Fin n → ↥shifts)

def observed (G : ChargeAt k I) (v : I → Ticket) :=
  let u := drawAll k I v
  G u.1 u.2.1 u.2.2.1 (fun i => Event.turn (v i) 44)

structure Pays (G : ChargeAt k I) (F : (I → Ticket) → ℚ) : Prop where
  stable : blind k e G
  nonneg : ∀ v, 0 ≤ observed k G v
  sites : ∀ v, 0 < F v → aligned k e x d v
  test : ∀ v, 0 < F v → passed k e v
  price : ∀ v, 0 < F v → F v ≤ observed k G v

theorem ticket_bound (G : ChargeAt k I) (F : (I → Ticket) → ℚ)
    (h : Pays k e x d G F) :
    avg F ≤ tapeAvg k G * ((fixed x c d : ℚ) / 1020^(1+c+n)) := by
  rw [← test_avg]
  apply raw_bound k e G _ h.stable F
  intro v
  change F v ≤ observed k G v * testColumn x d ((drawAll k I v).2.2.2 ∘ e)
  by_cases pos : 0 < F v
  · rw [tested_eq k e x d (h.sites v pos),if_pos (h.test v pos),mul_one]
    exact h.price v pos
  exact (not_lt.mp pos).trans (mul_nonneg (h.nonneg v) (by
    unfold testColumn
    split <;> norm_num))

theorem names_bound {A : Type} (S : Finset A) (names : A → Names c n ↪ I)
    (G : A → ChargeAt k I) (F : A → (I → Ticket) → ℚ) (K : ℚ) (r : ℕ)
    (h : ∀ a ∈ S, Pays k (names a) x d (G a) (F a))
    (cap : ∑ a ∈ S, tapeAvg k (G a) ≤ K * ((r:ℚ)/2048)^n) :
    ∑ a ∈ S, avg (F a) ≤ fixedRate x K c r d := by
  refine (sum_le_sum fun a ha => ticket_bound k (names a) x d (G a) (F a) (h a ha)).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right cap (by positivity :
    0 ≤ (fixed x c d : ℚ) / 1020^(1+c+n))).trans_eq ?_
  unfold fixedRate
  ring

#print axioms ticket_bound
#print axioms names_bound
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
