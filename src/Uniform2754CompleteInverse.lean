import Uniform2754CompleteSparse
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

/-- Fixing the source and destination leaves only the early count, the
return count, and (in the final block) the number released from b. -/
def inverseShape (e : Bool) (p z : Rolling.Census) (j a r : ℕ) : CarrierAccept.Shape :=
  (z.centers,z.a-a,p.centers,a+(z.b-p.a-(if e then p.b-j else 0)),a,r)

theorem inverseRow (e : Bool) (p z : Rolling.Census) (σ : CarrierAccept.Shape)
    (v : shapeValid σ) (j l : ℕ)
    (ok : Rolling.admissible (unitOf σ) p j l)
    (chg : Rolling.changed e (unitOf σ) p j l = z) :
    j ≤ p.b ∧ (e = false → j = p.b-z.c) ∧ l = p.c+p.d-z.d ∧
    σ.2.2.2.2.1 ≤ z.a ∧ σ.2.2.2.2.2 ≤ j+l ∧
    σ = inverseShape e p z j σ.2.2.2.2.1 σ.2.2.2.2.2 := by
  subst z
  obtain ⟨k,f,i,m,a,r⟩ := σ
  simp only [shapeValid,Rolling.admissible,unitOf] at v ok
  cases e <;> simp [Rolling.changed,unitOf,inverseShape] <;> omega

def choices (e : Bool) (p z : Rolling.Census) : Finset CarrierAccept.Shape :=
  let J := if e then range (p.b+1) else {p.b-z.c}
  J.biUnion fun j => (range (z.a+1)).biUnion fun a =>
    (range (j+(p.c+p.d-z.d)+1)).image fun r => inverseShape e p z j a r

theorem choicesCover (e : Bool) (p z : Rolling.Census) (σ : CarrierAccept.Shape)
    (v : shapeValid σ) (h : Rolling.lane e (unitOf σ) p z ≠ 0) :
    σ ∈ choices e p z := by
  by_contra bad
  apply h
  refine sum_eq_zero fun j _ => sum_eq_zero fun l _ => ?_
  rw [Rolling.advance,if_neg,mul_zero]
  rintro ⟨ok,chg⟩
  obtain ⟨hj,hc,hl,ha,hr,eq⟩ := inverseRow e p z σ v j l ok chg
  apply bad
  refine mem_biUnion.mpr ⟨j,?_,mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le ha),
    mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (hl ▸ hr)),eq.symm⟩⟩⟩
  cases e
  · exact mem_singleton.mpr (hc rfl)
  · exact mem_range.mpr (Nat.lt_succ_of_le hj)

#print axioms choicesCover

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
