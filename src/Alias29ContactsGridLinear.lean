import Alias29ContactsGridBuild
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
theorem linearExact (p : Block) (exactM : ∀ w, p.μ.ev (p.pre.g w) = p.pre.m w) :
    Load.linearFee p = p.value id := by
  change p.μ.ev p.extra + ∑ w, p.pre.x w * p.pre.m w =
    p.μ.ev (fun c => p.extra c + ∑ w, p.pre.x w * p.pre.g w c)
  rw [RootGame.add,interchange p.μ (fun w c => p.pre.x w * p.pre.g w c)]
  apply congrArg (p.μ.ev p.extra + ·)
  apply sum_congr rfl
  intro w _
  rw [RootGame.mul,exactM]
variable (k : Fin 3) {n : ℕ} (hn : 0 < n) (b : Build k n)
theorem physicalLinear :
    Load.linearFee (physical k hn b) = (physical k hn b).value id := by
  apply linearExact
  intro w
  let p := routeOf k ∘ b.1
  change (guardLaw (Fin n)).ev ((guardData p).g w) = (guardData p).m w
  rw [guardMean]
  simp only [guardData,momentAt,pow_one]
theorem integratedLinear :
    avg (fun b : Build k n => Load.linearFee (physical k hn b)) =
      avg (External.regular k n) := by
  simp_rw [physicalLinear]
  exact integratedValue k hn id
#print axioms integratedLinear
end
end Short2755.Primary.RootGame.Alias29.Reentry
