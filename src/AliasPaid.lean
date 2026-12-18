import AliasAge
import TrackAlias
import ExactBit
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll truncated token

theorem projectionPaid (x : Phys) (v : Path) (seven : Bool) (target : ordinaryTarget x seven)
    (y b : ℕ) (a : echo x v=some (y,b)) :
    law (token x v) ≤ rolled x v 43 * (aliases seven * aliasUnit seven (restAge x v)/1024) := by
  have c := echoClass x v y b a
  have h : 0<y ∧ y<2048 := c.elim (fun e => e.symm ▸ target.1) (fun e => e.symm ▸ target.2.1)
  have ok : seven=true → y%256≠0 := by
    intro u
    rcases c with rfl|rfl
    · exact (target.2.2 u).1
    · exact (target.2.2 u).2
  apply (aliasMass x v y b a).trans
  rcases ordinaryLast x v target.1 target.2.1 (by rw [a]; simp) with ⟨e,m,r⟩|⟨n,j,eq,k,t,f,r,m⟩
  · exact fromDormant x v seven y b ok (by omega) e m r
  · rw [fromAge x v j r]
    exact groupedPrice x v seven n j y b eq k h c ok t f (representative x v) r m

def priceOne (x : Phys) (v : Path) (seven : Bool) :=
  rolled x v 43 *
    (if exactEnd x v then 1/2 else if echo x v=none then 1 else
      aliases seven * aliasUnit seven (restAge x v)/1024)

theorem singlePaid (x : Phys) (v : Path) (seven : Bool) (target : ordinaryTarget x seven) :
    law (token x v) ≤ priceOne x v seven := by
  rw [priceOne]
  split
  · exact trueBit _ _ (by assumption)
  cases a : echo x v with
  | none => rw [if_pos rfl,mul_one]; exact silentBit _ _
  | some z =>
    rcases z with ⟨y,b⟩
    rw [if_neg (by simp)]
    exact projectionPaid _ _ _ target _ _ a

#print axioms aliasStage
#print axioms singlePaid
end
end Short2755.Primary.Trio.Track
