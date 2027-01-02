import ReaderMeasureSeedFactory2752
import ReaderMeasureAtoms2752

/-! Exact fibres of the seed-indexed frozen record at fixed raw and private coins. -/
namespace Uniform2752.Reader.Prep.Measure.SeedFactory

open ShrincsGolf Alias29.Shortage Finset
open Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog renaming sub → signSub
open Alias29.U2752.Coupled (fillFree)
open Alias29.U2754.Images (RawTable)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 23000

variable {a : Adversary signSub.sizes} {Q : ℕ}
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

def records (raw : RawTable) (c : coin.I) : Finset (Snapshot (domain a Q) coin) :=
  univ.image (f.recordAt raw c)

def representative (raw : RawTable) (c : coin.I) (u : ↥(f.records raw c)) : Tables (domain a Q) :=
  (mem_image.mp u.property).choose

theorem representative_record (raw : RawTable) (c : coin.I) (u : ↥(f.records raw c)) :
    f.recordAt raw c (f.representative raw c u) = u.val :=
  (mem_image.mp u.property).choose_spec.2

private def recordSplit (raw : RawTable) (c : coin.I) :
    Tables (domain a Q) ≃ Σ u : ↥(f.records raw c), {x // f.recordAt raw c x = u.val} where
  toFun x := ⟨⟨f.recordAt raw c x, mem_image_of_mem _ (mem_univ x)⟩, ⟨x, rfl⟩⟩
  invFun t := t.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨u, _⟩, ⟨x, eq⟩⟩
    subst u
    rfl

def recordWeight (raw : RawTable) (c : coin.I) (u : ↥(f.records raw c)) : ℚ :=
  (Fintype.card Ans ^ Fintype.card (f.FreeSource raw c (f.representative raw c u)) : ℚ) /
    Fintype.card (Tables (domain a Q))

theorem record_mean (raw : RawTable) (c : coin.I) (G : Snapshot (domain a Q) coin → ℚ) :
    (𝔼 x : Tables (domain a Q), G (f.recordAt raw c x)) =
      ∑ u : ↥(f.records raw c), f.recordWeight raw c u * G u.val := by
  rw [Fintype.expect_eq_sum_div_card, ← Equiv.sum_comp (f.recordSplit raw c).symm,
    Fintype.sum_sigma, sum_div]
  refine sum_congr rfl fun u _ => ?_
  have hcard : Fintype.card {x // f.recordAt raw c x = u.val} =
      Fintype.card Ans ^ Fintype.card (f.FreeSource raw c (f.representative raw c u)) := by
    rw [← f.representative_record raw c u]
    exact f.record_card raw c _
  change (∑ x : {x // f.recordAt raw c x = u.val}, G (f.recordAt raw c x.val)) /
      Fintype.card (Tables (domain a Q)) = _
  simp_rw [show ∀ x : {x // f.recordAt raw c x = u.val}, G (f.recordAt raw c x.val) = G u.val
    from fun x => congrArg G x.property]
  rw [sum_const, card_univ, nsmul_eq_mul, hcard, Nat.cast_pow]
  unfold recordWeight
  ring

/-- The actual site uses only the record, the column and the spare table. -/
def siteAt (u : Snapshot (domain a Q) coin) (j : Column) (z : Tables (domain a Q)) : Site V :=
  let r := f.service u
  ⟨u.data (bank a Q) r.visits, r.sites, r.options, r.opening,
    u.installed (bank a Q) (secret j) (r.ordinary j z)⟩

theorem padded_siteAt (i : f.direct.pad.Index) :
    f.direct.pad.book.atIndex i =
      f.siteAt (f.record i.1) i.2.1 (fun d => i.2.2 (.inl d)) := rfl

theorem grouped_column_atom {D : Finset Query} (raw : RawTable) (c : coin.I) (j : Column)
    (z : Tables (domain a Q)) (live : Snapshot (domain a Q) coin → Prop) (y : D → Ans) :
    (𝔼 x : Tables (domain a Q), let u := f.recordAt raw c x
      let t := f.siteAt u j z
      if live u then
        (𝔼 w : Words (t.free j), if (fun d : D => fillFree (t.outside j) w d.val) = y
          then (1 : ℚ) else 0)
      else 0) =
      ∑ u : ↥(f.records raw c), let t := f.siteAt u.val j z
        if live u.val ∧ outsideAgrees (t.free j) (t.outside j) y
          then f.recordWeight raw c u / Fintype.card (Observed D (t.free j) → Ans)
          else 0 := by
  refine (f.record_mean raw c (fun u =>
    if live u then
      (𝔼 w : Words ((f.siteAt u j z).free j),
        if (fun d : D => fillFree ((f.siteAt u j z).outside j) w d.val) = y then 1 else 0)
    else 0)).trans ?_
  refine sum_congr rfl fun u _ => ?_
  by_cases l : live u.val
  · simp only [l, if_true, true_and, table_atom]
    by_cases h : outsideAgrees ((f.siteAt u.val j z).free j) ((f.siteAt u.val j z).outside j) y
    · simp [h, div_eq_mul_inv]
    · simp [h]
  · simp [l]

#print axioms record_mean
#print axioms grouped_column_atom
#print axioms recordAt_eq_iff
#print axioms record_mass

end
end Uniform2752.Reader.Prep.Measure.SeedFactory
