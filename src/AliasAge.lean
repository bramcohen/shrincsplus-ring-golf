import Tariff
import Seven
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

def restAge (x : Phys) (v : Path) := Nat.log 2 (truncated x v 43).rest - 1

theorem fromAge (x : Phys) (v : Path) (j : ℕ)
    (rest : (truncated x v 43).rest=2*2^j) : restAge x v=j := by
  rw [restAge,rest,mul_comm 2,←pow_succ,Nat.log_pow (by decide : 1<2)]
  omega

theorem aliasStage (j : ℕ) (h : j<44) (seven : Bool) :
    aliasUnit seven j = (if j<7 then 0 else if stage (42-j)=11 then recent 13 seven else
      ordinaryPrice (stage (42-j)) 13) := by
  have tab : ∀ k<44, ∀ b : Bool, aliasUnit b k =
      (if k<7 then 0 else if stage (42-k)=11 then recent 13 b else
      ordinaryPrice (stage (42-k)) 13) := by decide +kernel
  exact tab j h seven

def ordinaryTarget (x : Phys) (seven : Bool) :=
  (0<wanted x ∧ wanted x<2048) ∧ (0<other x ∧ other x<2048) ∧
    (seven=true → wanted x%256≠0 ∧ other x%256≠0)

theorem fromDormant (x : Phys) (v : Path) (seven : Bool) (y b : ℕ)
    (ok : seven=true → y%256≠0) (hy : y<2049)
    (e : (truncated x v 43).same=false) (empty : (truncated x v 43).marks=[])
    (r : (truncated x v 43).rest=2^44) :
    umean Path (fun w => if realizes w (truncated x v 43) ∧ Joint.terminal w y b then 1 else 0) ≤
      rolled x v 43 * (aliases seven * aliasUnit seven (restAge x v) /1024) := by
  rw [fromAge x v 43 (r.trans (by decide : (2:ℕ)^44=2*2^43))]
  have z : 15/16 ≤ rolled x v 43 := by
    apply le_trans _ (fullyPaid _ _ _)
    rw [Joint.mass,e,empty]; norm_num
  cases seven with
  | true =>
    apply (sevenFirstPhysical _ e y b hy (ok rfl)).trans
    norm_num [aliases,aliasUnit]
    linarith only [z]
  | false =>
    apply (firstPhysical _ e y b hy).trans
    norm_num [aliases,aliasUnit]
    linarith only [z]

#print axioms aliasStage
#print axioms fromDormant
end
end Short2755.Primary.Trio.Track
