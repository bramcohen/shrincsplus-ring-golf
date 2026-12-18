import Uniform2754ChainRepairTailRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
theorem averagePass {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (f : I → ℚ) (p : I × J → I × J) (e : Function.Involutive p) :
    avg f=avg (fun i => avg (fun j => f (p (i,j)).1)) := by
  let d : I × J ≃ I × J := ⟨p,p,e,e⟩
  have u := avgCongr d (fun x => f x.1)
  rw [avgProd,avgProd] at u
  simp only [avgConst] at u
  exact u

theorem averageEarlier (T : Finset (Fin n)) (f : DrawRanks n → ℚ) :
    avg f=avg (fun v => avg (fun R => f (switchRanks T v R))) := by
  let _ : Nonempty (Paired.Ranks ↥T) :=
    ⟨(fun i _ => ⟨0,(Paths.limits i.val).1⟩,fun i => ⟨0,(Paths.limits i.val).1⟩)⟩
  exact averagePass f (circuit T) (circuited T)
#print axioms averageEarlier
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

