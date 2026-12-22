import Uniform2754CompleteRateTape
import Uniform2754CompleteRankRaw
import Alias29FastRowsProof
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

open _root_.Uniform2754.RankRaw (Book)
namespace RawBridge

def project (P : Book) : Projection := ⟨P.size,P.indices,P.words⟩

def subset (m : ℕ) := univ.filter (fun a : Fin 4 => (m >>> a.val) % 2 = 1)

open _root_.Uniform2754.RankRaw

theorem term_eq (j : ℕ) (t : Digits) (c s : Bool) :
    side j t c s = fastSide j t c s := by
  rw [_root_.Uniform2754.RankRaw.side,Paths.cntFast]
  cases c <;> cases s <;>
    simp only [sideWith,fastSide,runMenu,List.map_cons,List.map_nil,List.sum_singleton] <;> rfl

theorem cover_eq {P : Book} {j : Fin 11} {m : ℕ} (h : Covers P j.val m) :
    (project P).Covers j (subset m) := by
  intro y
  refine ⟨(h y.val y.isLt).1,fun a => ((h y.val y.isLt).2 a).trans ?_⟩
  have e : (4*j.val+a.val)%4 = a.val := by omega
  simp only [ceilingDigits,subset,mem_filter,mem_univ,true_and,Paths.vec,Paths.digitAt,e]
  rfl

theorem match_eq {P : Book} {j : Fin 11} (h : Matches P j.val) :
    (project P).Matches j P.tape := by
  intro i hi
  obtain ⟨m,a⟩ := h i hi
  rw [histogram,Paths.accFast] at m
  refine ⟨m,fun c s => (a c s).trans (term_eq ..)⟩

theorem packed_eq {P : Book} {j : Fin 11} {m : ℕ} (h : Covers P j.val m)
    (t : Matches P j.val) (u v R : ℕ) :
    calculate P u v R = packedMoment j (subset m) u v R := by
  rw [← Projection.calculate_eq (cover_eq (j:=j) h) (match_eq (j:=j) t), calculate, Paths.accFast]
  rfl

#print axioms packed_eq

end RawBridge

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
