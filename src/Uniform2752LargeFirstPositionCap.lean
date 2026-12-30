import Uniform2752LargeFirstRelative

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace UnionLaw
open Refresh
variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]

theorem zero_position (s : V → L → Site) (x : Site) (Y : V → ℚ) (d : Fin 0 → Shift) :
    positionMass s x d Y = avg Y := by
  have all (v : V) (g : Fin 0 → L) : positioned (s v) x g d :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  simp only [positionMass,all,if_true,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_fin,pow_zero,nsmul_eq_mul,Nat.cast_one,one_mul]

theorem price_from_positions (s : V → L → Site) (x : Site) (c r : ℕ) (Y : V → ℚ)
    (hy : ∀ v, 0 ≤ Y v) (active : ∀ v, Y v ≠ 0 → (atCenter (s v) x).card = c)
    (K : ℚ) (paid : ∀ n : Fin 5, ∀ d : Fin n.val → Shift,
      positionMass s x d Y ≤ ((r : ℚ) / 2048)^n.val * K) :
    cappedBill s x Y ≤ guardPrice guardCounts c r * K := by
  have base := paid 0 Fin.elim0
  change positionMass s x (Fin.elim0 : Fin 0 → Shift) Y ≤ ((r : ℚ) / 2048)^0 * K at base
  rw [zero_position,pow_zero,one_mul] at base
  have pos : 0 ≤ avg Y :=
    div_nonneg (sum_nonneg fun v _ => hy v) (by positivity)
  exact capped_price s x c r Y hy active K (pos.trans base) base paid

end UnionLaw
namespace Tariff
open Contacts PhysicalRanks Paths Batch Donor UnionLaw Refresh
open Uniform2752InteriorBandTariff
variable {q : ℕ}

theorem trial_price (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (z : ℕ) (B : ℚ)
    (paid : ∀ n : Fin 5, ∀ d : Fin n.val → Shift,
      positionMass (relSites k) 0 d (trialMass P k j b t S K T) ≤
        ((z : ℚ) / 2048)^n.val * B) :
    meanBill P k j b t S K T ≤
      guardPrice guardCounts (t.state (Fin.last 11)).1.val z * B *
        ((Event.width k ^ q : ℕ) : ℚ) := by
  refine (mean_le_trial P k j b t S K T).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine price_from_positions (relSites (q := q) k) 0 (t.state (Fin.last 11)).1.val z
    (trialMass P k j b t S K T) ?_ ?_ B paid
  · intro v
    unfold trialMass
    exact mass_nonneg P k j b t v.1 S K T v.2
  intro v live
  unfold relSites
  rw [center_zero]
  exact mass_count P k j b t v.1 S K T v.2 live

end Tariff
namespace Tariff
open Contacts Paths Batch UnionLaw Refresh
open Uniform2752InteriorBandTariff
variable {q : ℕ}

def beforeGuard (p : Tariff) (k : Fin 3) (q e j : ℕ) (t : Timeline) :=
  remaining (fun _ : SweepMatrix.FirstState => 1) p.initial.normal
    ((p.rates k).exactFlow Rank.alphabet p.initial k j (past (fourth k q) e) e) t.state t.arrivals

def available (p : Tariff) (k : Fin 3) (q e j : ℕ) (t : Timeline) : ℚ :=
  (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) * p.beforeGuard k q e j t /
    ((Event.width k ^ q : ℕ) : ℚ)

def terminalRate (p : Tariff) (t : Timeline) :=
  p.guard (decide (4 ≤ (t.state (Fin.last 11)).2.val))

theorem scale_available (p : Tariff) (k : Fin 3) (q e j : ℕ) (t : Timeline) :
    guardPrice guardCounts (t.state (Fin.last 11)).1.val (p.terminalRate t) *
        p.available k q e j t * ((Event.width k ^ q : ℕ) : ℚ) =
      (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) *
        scheduleBill (p.rates k) Rank.alphabet p.initial k q e j t := by
  have hw : 0 < Event.width k := by unfold Event.width; positivity
  unfold available
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
  unfold beforeGuard scheduleBill remaining
  rw [mul_one,mul_comm,mul_assoc] <;> rfl

def positionCap (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (K : Consts) (T : ℕ → Terms) : Prop :=
  ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
    ∀ n : Fin 5, ∀ d : Fin n.val → Shift,
      positionMass (relSites k) 0 d (trialMass P k j b t S K T) ≤
        ((p.terminalRate t : ℚ) / 2048)^n.val * p.available k q e j t

theorem covers_of_positions (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (hj : j < 36) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
    (cap : p.positionCap P k e j b K (termList K q z u d)) :
    p.covers P k e j b := by
  refine covers_of_plan p P k e j b hj vz book K hu check fun t ht S hs => ?_
  refine (plan_le_mean P k j b t S K _ hj).trans ?_
  exact (trial_price P k j b t S K _ _ _ (cap t ht S hs)).trans_eq
    (scale_available p k q e j t)

end Tariff
#print axioms UnionLaw.zero_position
#print axioms UnionLaw.price_from_positions
#print axioms Tariff.trial_price
#print axioms Tariff.scale_available
#print axioms Tariff.covers_of_positions
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
