import SignLogUpperDivisor2752

/-! See SignLogUpperCarry2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer lower resultPC)
open Attached.Route (Request cursor depth row Fields shift)
open Attached.Route.LowerCall (parent Preserved Safe)
open Alias29.U2752.LogHeap.Logical (Inputs Heap H₀ links_zero shape_zero)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber judgeIndex OffersAt together FinishAt Won)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.LogRows (upperDigits digit upper_bound digit_bound)
open Uniform2752.CountScreen (newCT)
open Issue (Prefix)
open Retry.A5 (CallSide chosenAt)
open LowerLeaf (seedWords)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
variable {l : Layer} {p : Place} {v s t d r b c : MachineState} {h g : Hash} {y : ℕ}

open Alias29.U2752.KeygenPath (queryTrace)
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.SignRows (AddressStages Within within_mono)
open Uniform2752.SignRows.Record (replay)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.Asked (projected restrict_eval)
open Uniform2752.GiveUp.LogRows (Reached)
variable {sk : SecretKey} {m : Message} {sa : Salt} {a : BitVec 256}
    {tree : MachineState} {mark : Mark}

theorem self_cover {α : Type} (h : Hash) (f : OracleComp HashSpec α) :
    Within {q | q ∈ queryTrace h f} h f := by
  induction f using OracleComp.inductionOn with
  | pure => trivial
  | query_bind q k ih =>
    change q ∈ q :: queryTrace h (k (h q)) ∧
      Within {x | x ∈ q :: queryTrace h (k (h q))} h (k (h q))
    exact ⟨(List.mem_cons_self ..),within_mono (fun _ hx => List.mem_cons_of_mem _ hx) _ (ih (h q))⟩

-- SignLogOwnerReferenceCarry2752.md
theorem recordBoundEvery {L : Type} (p : Place) (l : Layer)
    (u : Addr) (f : L → Place) (i j : L)
    (base : f i = basePlace p l) (chosen : f j = chosenAt p l) (y : ℕ)
    (ready : LogCap.Ready (initialState sub .sign (sk,m)) tree h mark 0 0
      (evalWithAnswerFn h (launch sk m))) :
    let stage := evalWithAnswerFn h (AddressStages.selectLeaf (segment sk m u
      (fun v => fromLeaf (fun x => run v l y (f x)) i l)) j)
    stage.2.1 = true → stage.2.2 < Lower.divisor (lower l) := by
  intro stage ok
  let H := projected (permitted u) h
  let F := run (evalWithAnswerFn h (launch sk m)) l y (basePlace p l)
  let G := (evalWithAnswerFn H (Uniform2752.SignRows.Record.run F (fun _ => 0))).2
  have success : (evalWithAnswerFn H F).1.pc = successPC l := by
    unfold F
    rw [← base]
    exact of_decide_eq_true ((flag u f i j l y sk m h).symm.trans ok)
  have again : evalWithAnswerFn G F = evalWithAnswerFn H F :=
    Uniform2752.SignRows.Record.replay H F (fun _ => 0) F (self_cover H F)
  have yes : (evalWithAnswerFn G F).1.pc = successPC l := by rw [again,success]
  have b := pairedBoundEvery ready p l G y yes
  simp only [stage,AddressStages.select_eval,segment,evalWithAnswerFn_bind,restrict_eval,
    fromLeaf,evalWithAnswerFn_pure,base,chosen]
  exact b

theorem record_bound {L : Type} (p : Place) (l : Layer) (low : l ≠ .ht0)
    (u : Addr) (f : L → Place) (i j : L)
    (base : f i = basePlace p l) (chosen : f j = chosenAt p l) (y : ℕ)
    (ready : LogCap.Ready (initialState sub .sign (sk,m)) tree h mark 0 0
      (evalWithAnswerFn h (launch sk m))) :
    let stage := evalWithAnswerFn h (AddressStages.selectLeaf (segment sk m u
      (fun v => fromLeaf (fun x => run v l y (f x)) i l)) j)
    stage.2.1 = true → stage.2.2 < Lower.divisor (lower l) :=
  recordBoundEvery p l u f i j base chosen y ready

theorem previous_bound (ready : LogCap.Ready (initialState sub .sign (sk,m)) tree h mark 0 0
      (evalWithAnswerFn h (launch sk m)))
    (reach : Uniform2752.GiveUp.LogRows.Reached (rowIndex l) p (S sk m sa a) h) :
    rowTarget sk m sa a h p l < newCT (rowIndex l).val := by
  cases l with
  | ht2 => decide
  | ht1 =>
    exact record_bound p .ht2 (by intro e; cases e) (.top p.2.2.2) (fun x => (0,0,x,p.2.2.2))
      0 p.2.2.1 rfl rfl 0 ready (reach.third (by decide))
  | ht0 =>
    exact record_bound p .ht1 (by intro e; cases e) (.suffix p.2.2) (fun x => (0,x,p.2.2))
      0 p.2.1 rfl rfl ((S sk m sa a).r3 h p).2.2 ready (reach.second (by decide))

#print axioms self_cover
#print axioms recordBoundEvery
#print axioms record_bound
#print axioms previous_bound
end Alias29.U2752.SignerLog.Scan.TargetStages.Carry
