import ReaderMeasureSeedFactory2752

/-! Exact fibres of the seed-indexed frozen record at fixed raw and private coins. -/
namespace Uniform2752.Reader.Prep.Measure.SeedFactory

open ShrincsGolf Alias29.Shortage Finset
open Alias29.U2752 (legacy2752 SignerLog)
open Alias29.U2754.Images (RawTable)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 23000

variable {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
    {input : Input legacy2752.sizes .sign} {coin : Draw} {V : Type}
    (f : SeedFactory a Q input coin V)

def recordAt (raw : RawTable) (c : coin.I) (x : Tables (domain a Q)) :
    Snapshot (domain a Q) coin :=
  f.record ⟨(raw, ()), c, x⟩

theorem recordAt_eq_iff (raw : RawTable) (c : coin.I) (x y : Tables (domain a Q)) :
    f.recordAt raw c y = f.recordAt raw c x ↔
      ∀ d, f.retained raw c x d → x d = y d := by
  constructor
  · intro eq d keep
    have h := congrArg (fun u : Snapshot (domain a Q) coin => u.retained d) eq
    change (if f.retained raw c y d then some (y d) else none) =
      (if f.retained raw c x d then some (x d) else none) at h
    rw [if_pos keep] at h
    split at h
    · exact (Option.some.inj h).symm
    · contradiction
  · intro same
    exact (f.record_eq ⟨(raw, ()), c, x⟩ y same).symm

abbrev FreeSource (raw : RawTable) (c : coin.I) (x : Tables (domain a Q)) :=
  {d : ↥(domain a Q) // ¬ f.retained raw c x d}

def recordFibre (raw : RawTable) (c : coin.I) (x : Tables (domain a Q)) :
    {y : Tables (domain a Q) // f.recordAt raw c y = f.recordAt raw c x} ≃
      (f.FreeSource raw c x → Ans) where
  toFun y d := y.val d.val
  invFun w := ⟨fun d => if h : f.retained raw c x d then x d else w ⟨d, h⟩,
    (f.recordAt_eq_iff raw c x _).mpr (fun d h => (dif_pos h).symm)⟩
  left_inv y := by
    apply Subtype.ext
    funext d
    by_cases h : f.retained raw c x d
    · exact (dif_pos h).trans ((f.recordAt_eq_iff raw c x y.val).mp y.property d h)
    · exact dif_neg h
  right_inv w := by
    funext d
    exact dif_neg d.property

theorem record_card (raw : RawTable) (c : coin.I) (x : Tables (domain a Q)) :
    Fintype.card {y : Tables (domain a Q) // f.recordAt raw c y = f.recordAt raw c x} =
      Fintype.card Ans ^ Fintype.card (f.FreeSource raw c x) := by
  rw [Fintype.card_congr (f.recordFibre raw c x), Fintype.card_fun]

theorem record_mass (raw : RawTable) (c : coin.I) (x : Tables (domain a Q)) :
    (𝔼 y : Tables (domain a Q), if f.recordAt raw c y = f.recordAt raw c x then (1 : ℚ) else 0) =
      (Fintype.card Ans ^ Fintype.card (f.FreeSource raw c x) : ℚ) /
        Fintype.card (Tables (domain a Q)) := by
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype, f.record_card raw c x, Nat.cast_pow]

#print axioms recordAt_eq_iff
#print axioms record_mass

end
end Uniform2752.Reader.Prep.Measure.SeedFactory
