import Uniform2754CompleteSieveValue
import Uniform2754CompleteEntry
import Uniform2754CompleteRankCatalog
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

open _root_.Uniform2754.RankRaw (bank)
open RawBridge

def rankValue (d u v i : ℕ) (m : Mask) :=
  _root_.Uniform2754.RankRaw.coefficient (fun x => bank (d/4) x.val) u v i (maskIndex m)

theorem scale_pos (j : Fin 11) (u v : ℕ) : 0 < rankScale j u v := by
  have h := (Paths.limits j.val).1
  unfold rankScale sideDen
  positivity

theorem rankValue_eq (lo : 1 ≤ d/4) (hi : d/4 ≤ 8) (sz : σ.1 + σ.2.1 ≤ n)
    (ok : shapeValid σ) (m : Mask) (hm : m ∈ masks) :
    (rankPoly n d σ m).value = (rankValue d σ.1 σ.2.1 σ.2.2.1 m : ℚ) /
      rankScale ⟨d/4,by omega⟩ σ.1 σ.2.1 := by
  let j : Fin 11 := ⟨d/4,by omega⟩
  let L := rankScale j σ.1 σ.2.1
  have lp : (0:ℚ) < L := by exact_mod_cast scale_pos j σ.1 σ.2.1
  let F := fun v => (rankPoly n d σ v).value * L
  have nn (v : Mask) : 0 ≤ F v :=
    mul_nonneg (sum_nonneg (rankPoly n d σ v).nn) lp.le
  apply (eq_div_iff lp.ne').mpr
  symm
  unfold rankValue _root_.Uniform2754.RankRaw.coefficient
  refine sieve_exact F nn _ ?_ m hm
  intro i
  obtain ⟨a,b,c⟩ := _root_.Uniform2754.RankRaw.verified (d/4) lo hi i
  simp only [F,←sum_mul]
  rw [entry_eq (j:=j) a b c _ _ _ ok.1,rankMoment n d j.isLt _ σ sz,moment_eq]
  exact (div_mul_cancel₀ _ lp.ne').symm

#print axioms rankValue_eq

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
