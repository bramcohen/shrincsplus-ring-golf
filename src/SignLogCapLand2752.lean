import SignLogCapWalk2752
import SignLogPathCut2752

/-! See docs/reduction/SignLogCapLand2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer lower)
open Attached.Route (Request row)
open Attached.Route.LowerCall (parent)
open TargetStages (stop successPC)
open TargetStages.Issue (Prefix TreePath treeRun)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {ι : Type} {l : Layer} {s : MachineState} {h : Hash} {p : Place}
    {c : Fin (newCT (parent l).idx)} {f : ι → Ans} {xs : List ι}

def Prepared (h : Hash) (p : Place) (l : Layer) (c : Fin (newCT (parent l).idx))
    (f : ι → Ans) (xs : List ι) (s : MachineState) : Prop :=
  ∃ t old decoded n k j, Prefix image h (stop l) s t j ∧ j ≤ 10000000 ∧
    Request LogCap.extra old decoded p n k l t ∧ allCounts (Bitmap.mem t) ∧
    OrderedAfter h p l c f xs t

theorem win_room (l : Layer) :
    10000000 + (4 + leafSteps l + fuel l) + (684*9+682) ≤ CYCLE_LIMIT := by
  have price := LowerLeaf.All.prices l
  unfold leafSteps
  cases l <;> simp only [Prod.mk.injEq] at price <;> rw [price.1,price.2] <;> decide +kernel

theorem Prepared.success (ready : Prepared h p l c f xs s) (size : xs.length ≤ credit l)
    (win : lost (strictHit c) (matchOffer c) f xs 14 = false) :
    (treeRun h s l).1.pc = successPC l := by
  obtain ⟨t,old,decoded,n,k,j,pre,limit,req,tab,order⟩ := ready
  obtain ⟨u,b,front,cost,back,hit,_⟩ := request_win req tab order size win
  have prev := req.toSaved.move back.frame back.base
  obtain ⟨cur,pairs,pick⟩ := back.selected hit
  have args := pick.inputs prev (cur.trans req.cursor)
  obtain ⟨v,d,path,tail,_⟩ := PathWindow.cut h args back.back hit
  have full : TreePath h l s v (j+b+d) :=
    ⟨(pre.trans front).trans path.path,path.pc⟩
  have depth := (Lower.depth_bound (lower l) (row p l)).2
  have total := win_room l
  have small : j+b+d ≤ CYCLE_LIMIT := by omega
  rw [(full.result small).1]
  exact path.pc

theorem Prepared.failure (ready : Prepared h p l c f xs s) (size : xs.length ≤ credit l)
    (miss : (treeRun h s l).1.pc ≠ successPC l) :
    lost (strictHit c) (matchOffer c) f xs 14 = true := by
  cases e : lost (strictHit c) (matchOffer c) f xs 14 with
  | true => rfl
  | false => exact absurd (ready.success size e) miss

#print axioms win_room
#print axioms Prepared.success
#print axioms Prepared.failure

end Alias29.U2752.SignerLog.Scan.Offers
