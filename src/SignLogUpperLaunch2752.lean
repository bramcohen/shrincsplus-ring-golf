import SignLogUpperRecorded2752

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

open Alias29.Contest (extend)
open Alias29.Contest.SaltWire (Salt)
open Alias29.Images.FieldTree (Node)
open Alias29.Shortage (Ans)
open Uniform2752.GiveUp
open Uniform2752.Asked (projected restrict_eval)
variable {sk : SecretKey} {m : Message} {sa : Salt} {a : BitVec 256}
    {pair : Node × Node} {D : Finset Query} {i : Fin 4}

theorem pair_good (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair) :
    evalWithAnswerFn h (markedLost sk (Signer.TopTokens.mark pair)) = false := by
  rw [markedLost, Marks.eval_lostMu, Keygen.Plan.lost, KeygenTie.model,
    evalWithAnswerFn_map, evalWithAnswerFn_map]
  simp [top,markOf]

theorem launch_eq (sk : SecretKey) (m : Message) (u : D → Ans)
    (v : LogRows.R D i.val p → Ans) :
    evalWithAnswerFn (InstalledRows.raw (i := i) (p := p) u v) (launch sk m) =
    evalWithAnswerFn (extend D ∅ u) (launch sk m) := by
  rw [launch,restrict_eval,restrict_eval]
  suffices eq : projected common (InstalledRows.raw (i := i) (p := p) u v) =
      projected common (extend D ∅ u) by rw [eq]
  funext q
  unfold projected
  by_cases ok : common q
  · rw [if_pos ok,if_pos ok]
    apply LogRows.extend_out u v
    intro j e
    subst q
    exact Option.noConfusion (ok.2.symm.trans j.property.2.1)
  · rw [if_neg ok,if_neg ok]

theorem fixed_carry (v : MachineState) (p : Place) (l : Layer)
    (y : ℕ) (small : y < newCT (rowIndex l).val) :
    ∃ c : Fin (newCT (rowIndex l).val),
      ∀ t, RowEntry (basePlace p l) l v y t → (t.getMem 0x18f0).toNat = c.val := by
  by_cases top : l = .ht2
  · subst l
    let x := HT3.label (canonical v (basePlace p .ht2)) p.2.2.2.val % 55304
    have bound : x < 55304 := Nat.mod_lt _ (by decide)
    refine ⟨⟨x,bound⟩,?_⟩
    intro t entry
    have out := entry.2.2
    rw [if_pos rfl] at out
    rw [out.target,HT3.word,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show x < 2^64 by omega)
  · refine ⟨⟨y,small⟩,?_⟩
    intro t entry
    have out := entry.2.2
    rw [if_neg top] at out
    have bound : newCT (rowIndex l).val < 2^64 := by cases l <;> decide
    rw [out,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small.trans bound)]

theorem input_word (p : Place) (l : Layer) :
    (BitVec.ofNat 64 (treeNumber (basePlace p l) l)).toNat =
      upperDigits p (layerNumber l).castSucc := by
  have eq : treeNumber (basePlace p l) l = upperDigits p (layerNumber l).castSucc := by
    cases l <;> rfl
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (upper_bound _ _)]

#print axioms pair_good
#print axioms launch_eq
#print axioms fixed_carry
#print axioms input_word
end Alias29.U2752.SignerLog.Scan.TargetStages.Carry
