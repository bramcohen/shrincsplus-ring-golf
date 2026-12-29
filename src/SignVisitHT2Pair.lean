import SignHT3OpenPath
import SignHistoryTrace
import SignMenuRouteKeyed
import SignRouteTipAtPair
import SignVisitRoute

/-! From the selected salt of a live visit to the first matched pair
of HT2. The request and the count tables come from the same scan.
No continuation of the lower search is needed for this prefix. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Attached.Route (Request Keyed begin_requests_keyed keyed_preserved)
open Attached.Route.LowerCall (Readback Environment safe_words)
open Attached.Route.LowerCall.Tip (PairEntry TwoTips loaded_pair)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {input : ShrincsGolf.Input images2752.sizes .sign} {h : Hash}
  {old : MachineState} {mark : Mark} {p : Place} {n b : Nat} {st : St}

/-- Count the issued one-block queries even when the segment budget
has been weakened. -/
private theorem traced {s : MachineState} {post : MachineState → Prop}
    {tr : List Query} {cost overhead : Nat}
    (path : TFixed image h post s tr cost overhead)
    (one : ∀ q ∈ tr, q.blocks = 1) : ∃ t, Run h s t tr.length ∧ post t := by
  induction path with
  | next done => exact ⟨_,.steps (Steps.refl _),done⟩
  | steps go _ ih =>
    obtain ⟨t,run,done⟩ := ih one
    exact ⟨t,by simpa using Run.trans (.steps go) run,done⟩
  | @hash s q tr b o op _ ih =>
    obtain ⟨t,run,done⟩ := ih (fun x hx => one x (List.mem_cons_of_mem _ hx))
    have step : Run h s (writeHash s (h q)) 1 := by
      rw [← op.input]
      exact .hash op.op op.mode op.valid (op.input ▸ one q (by simp))
    exact ⟨t,by rw [List.length_cons,Nat.add_comm]; exact step.trans run,done⟩
  | weaken _ _ _ ih => exact ih one

/-- One block for the salt, none for the opening, at most 570411 for
the leaf builder and two for each HT2 tip. -/
theorem to_ht2_pair (live : Live (initialState images2752 .sign input) h mark
      (inv (initialState images2752 .sign input) h mark) (n+1) (b+1) st old)
    (select : Digest.select mark st.1
      (h (SaltWire.index (initialState images2752 .sign input) h (2^25 - (n+1)))) = some p) :
    let entry := initialState images2752 .sign input
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    ∃ tree paid d r u s t z v y x m k,
      Run h old paid 1 ∧ Paying old paid (2^25 - (n+1)) a p ∧
      AttachedEntry entry h old d n b a p ∧ HT3.Output p.2.2.2.val d r ∧
      Run h paid r 0 ∧ Request region old d p n b .ht2 r ∧ Data entry tree r mark ∧
      Run h r m k ∧ Run h old m (1+k) ∧ 1+k ≤ 570416 ∧
      Attached.Route.LowerCall.Loaded .ht2 h r u ∧
      TwoTips h .ht2 r u s t z v y ∧ PairEntry h .ht2 u y x m ∧
      m.pc = 0x50f8 ∧ Attached.Route.LowerCall.slots m = 1328199 ∧
      m.getMem 0x2008 = HT3.word p.2.2.2.val ∧ Environment .ht2 m ∧
      Keyed old m ∧ Data entry tree m mark ∧
      ∀ f, f < LowerLeaf.count .ht2 → Readback .ht2 h r u m f := by
  intro entry a
  obtain ⟨paid,digest,pay⟩ := traced (live.tscan (records_withMemory _ _ _)) (by
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    unfold SaltWire.index
    rfl)
  unfold Scanned at pay
  dsimp only at pay
  rw [select] at pay
  change Paying old paid (2^25 - (n+1)) a p at pay
  obtain ⟨tree,start⟩ := data live
  obtain ⟨d,r,_,_,walk,_,_,attached,top,req,key⟩ :=
    begin_requests_keyed (supported entry mark).bounds live input start.high select pay
      start.heap.children
  have here := start.move req.extra
  obtain ⟨u,s,t,z,v,y,x,m,k,first,bound,path,loaded,tips,pair⟩ :=
    loaded_pair h req here.counts
  have frame := (tips.init.frame.trans tips.transfer.frame).trans pair.transfer.frame
  have price : LowerLeaf.All.blocks .ht2 = 570411 :=
    congrArg Prod.fst (LowerLeaf.All.prices .ht2)
  rw [price] at bound
  have lower := first.trans path
  have opener : Run h old r 1 := digest.trans (.steps walk)
  refine ⟨tree,paid,d,r,u,s,t,z,v,y,x,m,_,digest,pay,attached,top,.steps walk,req,here,
    lower,opener.trans lower,?_,loaded,tips,pair,
    pair.pc,pair.slots_eq tips,?_,pair.transfer.env (tips.transfer.env tips.init.env),
    key.trans (keyed_preserved frame),here.move (fun x hx => frame x (safe_words x hx)),
    fun _ lt => pair.read tips loaded lt⟩
  · change 1+(k+(2+2)) ≤ 570416
    omega
  · exact (pair.index tips).trans (top.index.trans (HT3.Opening.tree_arg attached.coords))

#print axioms to_ht2_pair
end Alias29.U2752.Signer.Scan.VisitData
