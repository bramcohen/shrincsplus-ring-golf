import SignLogA5FirstCut2752
import SignLogA5LeafCalls2752
import SignLogStartupRoot2752

/-! Common calls of the builder and the first installed record. See SignLogA5SeekCalls2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Clear
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Alias29.Images.Tree (seed128)
open Uniform2752.Asked (calls calls_subset_footprint)
open Uniform2752.KeyTreeSep (footprint_of_qall)
open Scan.TargetStages (common common_mk top_header qall_leaves_common)
open Scan.TargetStages.Issue (Prefix TracePrefix)
open Signer.HT3Marks.Ordered (builderCalls exactCalls readout)
open HT3.FirstEntry (words)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def CommonPrefix (h : Hash) (s t : MachineState) (n : Nat) : Prop :=
  Prefix image h returnedPC s t n ∧
    ∃ qs, TracePrefix h returnedPC s t n qs ∧ ∀ q ∈ qs, common q

variable {s t u : MachineState} {h : Hash} {sk : SecretKey} {n m c b : Nat}

theorem CommonPrefix.trans (a : CommonPrefix h s t n) (b : CommonPrefix h t u m) :
    CommonPrefix h s u (n+m) := by
  obtain ⟨p,xs,l,ok⟩ := a
  obtain ⟨q,ys,r,safe⟩ := b
  exact ⟨p.trans q,xs ++ ys,l.trans r,fun x hx => (List.mem_append.mp hx).elim (ok x) (safe x)⟩

theorem commonSteps (run : Steps restricted s n c t) : CommonPrefix h s t n := by
  induction run with
  | refl => exact ⟨.refl,[],.refl,by simp⟩
  | step op step _ ih =>
    obtain ⟨go,fetch⟩ := cutSite _ _ op
    have no : ¬ returnedPC _ := fun e => go (.inr e)
    have one : CommonPrefix h _ _ 1 :=
      ⟨Prefix.ordinary no fetch step,[],TracePrefix.ordinary no fetch step,by simp⟩
    simpa only [Nat.add_comm 1] using one.trans ih

theorem commonBuilder (a : LeafAll.Returned .sign h (seed128 sk) s t)
    (stay : Within h s n) (run : LeafMark.Runs .sign h s t n c b)
    (len : n = LeafAll.treeSteps .sign) : CommonPrefix h s t n := by
  subst n
  have safe : SafeFetch Signer.image returnedPC h s (LeafAll.treeSteps .sign) := by
    intro j hj v i op
    have here := stay j hj
    exact ⟨fun e => here.beforeCut (.inr e),(fetch_eq here).trans op⟩
  have cut := run 0
  rw [Nat.zero_add,evaluated_execute_zero] at cut
  have old : evalWithAnswerFn h (Riscv.execute Signer.image (LeafAll.treeSteps .sign) s) =
      { exit := .unfinished, state := t, cycles := c, compressions := b } := cut
  have both := transported safe (by rw [old]; rfl)
  rw [old] at both
  refine ⟨both.1,_,both.2,?_⟩
  have eq : calls h (Riscv.execute Signer.image (LeafAll.treeSteps .sign) s) =
      calls h (Top.leaves sk) := readout (builderCalls a)
  rw [eq]
  exact fun q hq => footprint_of_qall _ _ (qall_leaves_common sk) q (calls_subset_footprint h _ _ hq)

theorem firstCommon (t : MachineState) : common (TopHash.packet (words t)) := by
  have low : (words t 0).setWidth 16 = (0x3100 : Word).setWidth 16 := by
    ext i hi
    simp [words,BitVec.getElem_setWidth]
  have eq := congrArg BitVec.toNat low
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth] at eq
  change (words t 0).toNat % 65536 = 12544 at eq
  exact common_mk (words t) (by omega) (top_header _ _ (by omega) (by omega) (by omega))

theorem commonRecord {P : MachineState → BitVec 256 → Prop}
    (sim : SimRun restricted s (hQuery (TopHash.packet (words s))) n
      (fun t a k => P t a ∧ k = ⟨n,c,1,1⟩))
    (path : ∀ fuel, evalWithAnswerFn h (Riscv.execute restricted (fuel+n) s) =
      (evalWithAnswerFn h (Riscv.execute restricted fuel t)).charge c 1) :
    CommonPrefix h s t n := by
  have safe : SafeFetch restricted returnedPC h s n := by
    intro j hj v i op
    have one := cutSite v i op
    exact ⟨fun e => one.1 (.inr e),one.2⟩
  have cut := path 0
  rw [Nat.zero_add,evaluated_execute_zero] at cut
  have old : evalWithAnswerFn h (Riscv.execute restricted n s) =
      { exit := .unfinished, state := t, cycles := c, compressions := 1 } := cut
  have both := transported safe (by rw [old]; rfl)
  have eq : calls h (Riscv.execute restricted n s) = [TopHash.packet (words s)] :=
    exactCalls (cost := ⟨n,c,1,1⟩) (sim.conseq le_rfl (fun _ _ _ post _ => post.2)) h
  rw [old,eq] at both
  exact ⟨both.1,_,both.2,by simpa using firstCommon s⟩

#print axioms CommonPrefix.trans
#print axioms commonSteps
#print axioms commonBuilder
#print axioms firstCommon
#print axioms commonRecord
end Alias29.U2752.SignerLog.HT3Clear
