import HeavyColumnFactor2752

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

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev ChargeAt (k : Fin 3) (A : Type) :=
  (A → Core k) → Strip A → (A → Event.Other k) → (A → Bool) → ℚ

def blind (k : Fin 3) (e : J ↪ I) (G : ChargeAt k I) :=
  ∀ a y d (u v : I → Bool), (∀ i, (∀ j, e j ≠ i) → u i = v i) → G a y d u = G a y d v

def tapeAvg (k : Fin 3) (G : ChargeAt k I) :=
  avg fun a => avg fun y => avg fun d => avg (G a y d)

def raw (k : Fin 3) (e : J ↪ I) (G : ChargeAt k I) (H : (J → Column) → ℚ)
    (x : I → Ticket) :=
  let v := drawAll k I x
  G v.1 v.2.1 v.2.2.1 (fun i => (v.2.2.2 i).1) * H (v.2.2.2 ∘ e)

theorem raw_mean (k : Fin 3) (e : J ↪ I) (G : ChargeAt k I) (H : (J → Column) → ℚ)
    (ok : blind k e G) :
    avg (raw k e G H) = tapeAvg k G * avg H := by
  letI : Nonempty Column := Fintype.card_pos_iff.mp (by rw [cardColumn]; decide)
  letI : Nonempty (Bool × Rank) :=
    ⟨(Classical.choice (inferInstance : Nonempty Column)).2⟩
  have inner (a y d) :
      avg (fun x : I → Column => G a y d (fun i => (x i).1) * H (x ∘ e)) =
        avg (G a y d) * avg H := by
    let f := fun x : I → Column => G a y d (fun i => (x i).1)
    have stable (x : I → Column) (z : J → Column) : f (put e x z) = f x := by
      apply ok a y d
      intro i hi
      rw [untouched e x z i hi]
    exact (factor e f H stable).trans
      (congrArg (· * avg H) (head_avg (B:=Bool × Rank) (G a y d)))
  rw [decompose k I]
  simp only [raw,Equiv.apply_symm_apply,inner,right_avg,tapeAvg]

theorem raw_bound (k : Fin 3) (e : J ↪ I) (G : ChargeAt k I) (H : (J → Column) → ℚ)
    (ok : blind k e G) (F : (I → Ticket) → ℚ) (h : ∀ x, F x ≤ raw k e G H x) :
    avg F ≤ tapeAvg k G * avg H :=
  (avgMono h).trans_eq (raw_mean k e G H ok)

#print axioms raw_mean
#print axioms raw_bound
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
