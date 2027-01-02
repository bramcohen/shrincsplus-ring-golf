import SignLogA5Actual2752
import ReaderLinkTop2752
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
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000


set_option autoImplicit false
variable {s t : MachineState} {h : Hash} {sk : SecretKey} {n c b : Nat}

theorem quietRestricted (run : Steps restricted s n c t) :
    Prefix image h returnedPC s t n ∧ TracePrefix h returnedPC s t n [] := by
  induction run with
  | refl => exact ⟨.refl,.refl⟩
  | step op step _ ih =>
    obtain ⟨go,fetch⟩ := cutSite _ _ op
    have no : ¬ returnedPC _ := fun e => go (.inr e)
    have path := (Prefix.ordinary no fetch step).trans ih.1
    have tr := (TracePrefix.ordinary no fetch step).trans ih.2
    simpa only [Nat.add_comm 1,List.nil_append] using And.intro path tr

theorem builderList (a : LeafAll.Returned .sign h (seed128 sk) s t)
    (stay : Within h s n) (run : LeafMark.Runs .sign h s t n c b)
    (len : n = LeafAll.treeSteps .sign) : Prefix image h returnedPC s t n ∧
      TracePrefix h returnedPC s t n (calls h (Top.leaves sk)) := by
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
  have eq : calls h (Riscv.execute Signer.image (LeafAll.treeSteps .sign) s) =
      calls h (Top.leaves sk) := readout (builderCalls a)
  rw [← eq]
  exact both

#print axioms quietRestricted
#print axioms builderList
end Alias29.U2752.SignerLog.HT3Clear

namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull leaves triples scan_queries root_narrow)
open Alias29.U2752.Top.Mem (sign_retrySeek sign_initial_seek sign_full)
open Signer.Entry (treeState)
open SignerLog (image sub)
open SignerLog.HT3Walk (liveCall)
open SignerLog.HT3Clear (CommonPrefix commonSteps commonBuilder)
open SignerLog.Scan.TargetStages (visit scan_common)
open Uniform2752.Asked (calls_subset_footprint)
open Uniform2752.KeyTreeSep (footprint_of_qall)
open Uniform2752.GiveUp.Phys.LogCapTail (CapActualCover)
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000


open SignerLog.HT3Clear (returnedPC dualTrace quietRestricted builderList silentSim restrictedTrace)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Asked (calls calls_bind calls_pure)
set_option autoImplicit false

theorem beforeTipList {sk : SecretKey} {s : MachineState} (pc : s.pc = 0x5808)
    (ra : s.getReg .x1 = 0x1010) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ z i, Prefix image h returnedPC s z i ∧
      TracePrefix h returnedPC s z i (calls h (leaves sk)) ∧ sign_retrySeek (evalWithAnswerFn h (leaves sk)) z := by
  obtain ⟨v,entry,out⟩ := liveCall.call pc
  have index := (out.regs .x11 (by decide)).trans zero
  obtain ⟨t,builder,d⟩ := LeafAll.tree .sign out.pc index (out.seed key) h
  have inner := SignerLog.HT3Builder.within h out.pc index
  have leaf := builderList (sk := sk) d inner builder rfl
  have ret : t.pc = 0x5818 := by rw [d.pc,out.ra]; rfl
  have link := d.saved.1.trans (out.saved.trans ra)
  have ix := d.saved.2.trans (out.index.trans zero)
  have records : ∀ f, f < 412 → Signer.HT3Marks.Triple t f
      ((triples (evalWithAnswerFn h (leaves sk))).getD f default) := by
    intro f hf
    have lt : f < (evalWithAnswerFn h (leaves sk)).length := by
      rw [(Top.leaves_shape h sk).1]
      exact hf
    apply Signer.HT3Coeff.triple_get lt
    rw [Signer.HT3Coeff.leaf_eq h sk hf]
    exact (Signer.HT3Coeff.returned d hf).triple
  obtain ⟨z,k,c,run,_,_,seek⟩ := sign_initial_seek _ ret link ix records
  obtain ⟨p,q⟩ := quietRestricted (h := h) entry
  obtain ⟨p',q'⟩ := quietRestricted (h := h) run
  refine ⟨z,_,(p.trans leaf.1).trans p',?_,seek⟩
  simpa only [List.nil_append,List.append_nil] using (q.trans leaf.2).trans q'

theorem installed_top_list (sk : SecretKey) (m : Message) (h : Hash) :
    calls h (topCall sk m) = calls h (root scanFull sk) := by
  have inputs : (readBuffer (initialState sub .sign (sk,m)) 0 32,
      readBuffer (initialState sub .sign (sk,m)) 48 32) = (sk,m) :=
    (loaded (kg := Keygen.Image2752.image) (sg := image) (vf := Verifier.image)
      .sign (sk,m) SignerLog.size_lt_limit).inputs
  have key : readBuffer (treeState (tailEntry sk m)) 0 32 = sk := (Prod.mk.inj inputs).1
  obtain ⟨z,i,path,trace,seek⟩ := beforeTipList (s := treeState (tailEntry sk m)) rfl rfl rfl key h

  have sim := silentSim (sign_full seek) (fun _ _ _ post => post.1)
  obtain ⟨c,post⟩ := sim.eval h
  obtain ⟨j,_,last,seen⟩ := restrictedTrace h z (Top.Mem.rootBound + Top.Mem.retrySteps + 10)
  rw [Signer.HT3Marks.Ordered.simCalls sim h] at seen
  have whole := path.trans last
  have list := trace.trans seen
  obtain ⟨_,v,k,_,back,cap,priced,_⟩ := pricedReturn sk m h
  have ref := (dualTrace priced).2.1
  have a := whole.finish (.inl post.1) (show i+j ≤ i+j+k by omega)
  have b := ref.finish (.inl back.2.1) (show k ≤ i+j+k by omega)
  have len : i+j = k := congrArg Prod.snd (a.symm.trans b)
  have room : i+j ≤ CYCLE_LIMIT := len.le.trans (cap.trans (by decide +kernel))
  have eq : calls h (topCall sk m) = _ := list.finish (.refl _) post.1 room
  have eraseMap {α β : Type} (f : α → β) (p : OracleComp HashSpec α) :
      calls h (f <$> p) = calls h p := by
    rw [map_eq_bind_pure_comp,calls_bind]
    simp
  rw [eq,root,calls_bind,eraseMap] <;> rfl

#print axioms beforeTipList
#print axioms installed_top_list
end Alias29.U2752.LogCap.BootProof
