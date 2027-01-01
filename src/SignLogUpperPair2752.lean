import SignLogA5TreeEntry2752
import SignLogUpperCoords2752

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

open Offers.Reentry (top_request restart)
open Retry.A5 (savedLabel)
variable {tree : MachineState} {mark : Mark} {input : ShrincsGolf.Input sub.sizes .sign}

def Lead (h : Hash) (v : MachineState) (p : Place) (l : Layer) (y : ℕ)
    (s : MachineState) : Prop :=
  (∃ n, Prefix image h (stop l) (start v p y l) s n ∧ n ≤ 5523) ∧
    Req v p l s ∧ LogCap.HasCounts s

-- SignLogOwnerReferenceCarry2752.md
theorem pairedEvery (ready : LogCap.Ready (initialState sub .sign input) tree g mark 0 0 v)
    (p : Place) (l : Layer) (h : Hash) (y : ℕ) :
    ∃ s t, Lead h v (basePlace p l) l y s ∧ Lead h v (chosenAt p l) l y t ∧
      s.getMem 0x18f0 = t.getMem 0x18f0 := by
  have zero : (basePlace p l).1.val = 0 := by cases l <;> rfl
  by_cases top : l = .ht2
  · subst l
    obtain ⟨s,i,left,lim,a,ct,out⟩ := top_request input ready h zero
    obtain ⟨t,j,right,cap,b,cu,last⟩ := top_request (p := chosenAt p .ht2) input ready h rfl
    refine ⟨s,t,⟨⟨i,left,lim⟩,a,ct⟩,⟨⟨j,right,cap⟩,b,cu⟩,?_⟩
    obtain ⟨_,scan⟩ := ready
    have data := scan.carry.path
    have eq := savedLabel (Offers.Reentry.heap data (basePlace p .ht2))
      (Offers.Reentry.heap data (chosenAt p .ht2)) p.2.2.2.isLt
    rw [out.target,last.target]
    exact congrArg (fun n => HT3.word (n % 55304)) eq
  · obtain ⟨s,left,a,ct,out⟩ := Offers.Reentry.restartDecoded input ready h top
      (Stores.A5.synthetic v (basePlace p l)) y
    obtain ⟨t,right,b,cu,last⟩ := Offers.Reentry.restartDecoded input ready h top
      (Stores.A5.synthetic v (chosenAt p l)) y
    exact ⟨s,t,⟨⟨4,left,by decide⟩,a,ct⟩,⟨⟨4,right,by decide⟩,b,cu⟩,out.trans last.symm⟩

theorem paired (ready : LogCap.Ready (initialState sub .sign input) tree g mark 0 0 v)
    (p : Place) (l : Layer) (low : l ≠ .ht0) (h : Hash) (y : ℕ) :
    ∃ s t, Lead h v (basePlace p l) l y s ∧ Lead h v (chosenAt p l) l y t ∧
      s.getMem 0x18f0 = t.getMem 0x18f0 :=
  pairedEvery ready p l h y

theorem index_nat (req : Req v p l s) :
    (s.getReg .x11).toNat = treeNumber p l := by
  rw [index_eq req,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have eq : treeNumber p l = upperDigits p (layerNumber l).castSucc := by cases l <;> rfl
  rw [eq]
  exact upper_bound _ _

def Back (h : Hash) (v : MachineState) (p : Place) (l : Layer) (y : ℕ)
    (s t : MachineState) : Prop :=
  (∃ n, Prefix image h (stop l) (start v p y l) t n ∧ n + 7000 ≤ CYCLE_LIMIT) ∧
    Preserved s t

theorem back_of_run {I : Inputs} {qs rs : List Query} {tag : Option Heap}
    (a : Lead h v p l y s) (build : Retry.A5.Builder h l s r qs)
    (shared : Retry.A5.Shared l I r) {j : ℕ}
    (path : Prefix image h (stop l) r b j) (cap : j ≤ 10 + (403 + 74 * LowerFrames.length l))
    (seek : Retry.A5.SeekEntry l I s r b)
    (run : LogHeap.Logical.Traverse.FinishRun l I h H₀ b tag rs t) :
    Back h v p l y s t := by
  obtain ⟨n,pre,lim⟩ := a.1
  obtain ⟨i,leaf,_,size⟩ := build.path
  obtain ⟨k,tail,_,cost⟩ := run.path
  have room := (seek.caller shared a.2.1.pad).2
  have price := Retry.request_room p l
  have bound : Retry.reportSteps l ≤ 721000000 := by cases l <;> decide
  have enough : 5523 + 721000000 + 7000 ≤ CYCLE_LIMIT := by decide +kernel
  exact ⟨⟨_,pre.trans (leaf.trans (path.trans tail)),by omega⟩,seek.frame.trans run.frame⟩

#print axioms pairedEvery
#print axioms paired
#print axioms index_nat
#print axioms back_of_run
end Alias29.U2752.SignerLog.Scan.TargetStages.Carry
