import Uniform2754CompleteCurve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

/-- Divide both lane rates by the full tape count before evaluating the mix. -/
theorem scaleMix (L : Rolling.Rates) (G : ℕ → ℚ) (i : ℕ) (c : ℚ) :
    Signed.mix (L.map fun r => (r.1*c,r.2*c)) G i = c^L.length * Signed.mix L G i := by
  induction L generalizing i with
  | nil => simp [Signed.mix]
  | cons r L ih =>
    simp only [List.map_cons,List.length_cons,Signed.mix,ih,pow_succ]
    ring

def codeMass (O : Finset (PrefixCode n)) :=
  (O.card : ℚ) / (64 * 255^15)^(n+1)

/-- Cancel the target tape and the n helper tapes exactly. -/
theorem normalize (O : Finset (PrefixCode n)) (r : Fin n → ℚ × ℚ) (G : ℕ → ℚ) :
    Signed.mix (List.ofFn (fun l => ((r l).1*2^46,(r l).2*2^46))) G 0 *
      Fintype.card Tape * (O.card : ℚ) / Fintype.card Ticket / Fintype.card (Bucket n) =
    codeMass O * Signed.mix (List.ofFn r) G 0 := by
  have e : List.ofFn (fun l => ((r l).1*2^46,(r l).2*2^46)) =
      (List.ofFn r).map (fun a => (a.1*2^46,a.2*2^46)) := by rw [List.map_ofFn];rfl
  have tap : (Fintype.card Tape : ℚ) = 2^46 := by simp [Tape];norm_num
  rw [e,scaleMix,List.length_ofFn,tap,div_div,owner_card,codeMass]
  have pow : (64:ℚ)^(n+1) * (2^46*255^15)^(n+1) =
      (2^46)^n * 2^46 * (64 * 255^15)^(n+1) := by
    rw [←pow_succ,←mul_pow,←mul_pow]
    ring
  rw [pow]
  field_simp

theorem normalizedRows (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (O : J → Finset (PrefixCode n))
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k B x (b i) (vs i)) →
      ∃ a, (∀ u, (owners (b,x),front s (drawOf (b,x)) u) ∈ O a) ∧
        ∀ i, seedsOf B b vs i ∈ S a (turnTape x) i)
    (d : J → Tape → Fin n → ℚ)
    (ok : ∀ i t l, Coins.stable (S i t l))
    (inv : ∀ i (b : Bonus n) t, S i (Coins.shift b t) = S i t)
    (den : ∀ i t l, Density.bounded s (S i t l) (d i t l))
    (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d))
    (r : J → Fin n → ℚ × ℚ) (G : ℕ → ℚ)
    (rate : ∀ i t l, ((Density.poolAt B s (S i t l) t false).card : ℚ) ≤ (r i l).1 * 2^46 ∧
      d i t l ≤ (r i l).2)
    (cap : ∀ k ≤ n, degreeRate k (rawTable s (fun b => (binTable n (W b)).step b)) ≤ G k) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ∑ i, codeMass (O i) * Signed.mix (List.ofFn (r i)) G 0 := by
  refine (rowBins h4 hs hB h26 hj P S O suf cover d ok inv den wave g M W bound).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  rw [sum_div,sum_div]
  apply sum_le_sum
  intro i _
  rw [←normalize]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  refine rowRate_cap B s (d i) (S i) _ _ G ?_ ?_ cap
  · intro t l
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans
      (den i t l (siteAt 0,fun _ => false))) (by positivity)
  intro t l
  exact ⟨(rate i t l).1,mul_le_mul_of_nonneg_right (rate i t l).2 (by positivity)⟩

#print axioms normalizedRows
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
