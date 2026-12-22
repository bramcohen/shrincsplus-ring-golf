import Uniform2754CompleteSieve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

open _root_.Uniform2754.RankRaw (addBit)
open RawBridge

theorem sieve_value (F : Mask → ℚ) (nn : ∀ v, 0 ≤ F v) (f : Fin 16 → ℕ)
    (eq : ∀ m, (f m : ℚ) = ∑ v ∈ above (subset m.val), F v)
    (l : List (Fin 4)) (nd : l.Nodup) (m : Fin 16) :
    (_root_.Uniform2754.RankRaw.sieve f l m : ℚ) = ∑ v ∈ selectedMasks l m, F v := by
  induction l generalizing m with
  | nil => simpa [ _root_.Uniform2754.RankRaw.sieve,selectedMasks] using eq m
  | cons a l ih =>
    obtain ⟨fresh,dl⟩ := List.nodup_cons.mp nd
    rw [_root_.Uniform2754.RankRaw.sieve]
    split
    next ha => rw [select_keep a l m ha,ih dl]
    next ha =>
      obtain ⟨keep,drop⟩ := select_split a l m ha fresh
      have splitSum : (_root_.Uniform2754.RankRaw.sieve f l (addBit m a) : ℚ) + (∑ v ∈ selectedMasks (a::l) m, F v) =
          (_root_.Uniform2754.RankRaw.sieve f l m : ℚ) := by
        rw [ih dl,drop,keep,ih dl]
        exact sum_filter_add_sum_filter_not _ _ _
      have le : _root_.Uniform2754.RankRaw.sieve f l (addBit m a) ≤ _root_.Uniform2754.RankRaw.sieve f l m := by
        have e : (_root_.Uniform2754.RankRaw.sieve f l (addBit m a) : ℚ) ≤ _root_.Uniform2754.RankRaw.sieve f l m :=
          by rw [← splitSum]; exact le_add_of_nonneg_right (sum_nonneg fun v _ => nn v)
        exact_mod_cast e
      rw [Nat.cast_sub le]
      linarith

def maskIndex (v : Mask) : Fin 16 :=
  ⟨(∑ a ∈ v.toFinset, 2^a.val) % 16, Nat.mod_lt _ (by decide)⟩

theorem selected_one : ∀ v ∈ masks, selectedMasks [0,1,2,3] (maskIndex v) = {v} := by
  decide +kernel

theorem sieve_exact (F : Mask → ℚ) (nn : ∀ v, 0 ≤ F v) (f : Fin 16 → ℕ)
    (eq : ∀ m, (f m : ℚ) = ∑ v ∈ above (subset m.val), F v)
    (v : Mask) (hv : v ∈ masks) :
    (_root_.Uniform2754.RankRaw.sieve f [0,1,2,3] (maskIndex v) : ℚ) = F v := by
  rw [sieve_value F nn f eq _ (by decide),selected_one v hv,sum_singleton]

#print axioms sieve_exact

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
