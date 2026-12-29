import SignVisitHT2Pair
import SignRouteTipParentRead

/-! The first HT2 parent after a paid salt. At the return to seek,
the signer still holds the selected tree index, the two child records
and the reply to the query reconstructed from the parent itself. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Attached.Route (Request Keyed keyed_preserved)
open Attached.Route.LowerCall (Readback Environment safe_words)
open Attached.Route.LowerCall.Tip (PairEntry TwoTips Returned ParentRead storedWords)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 300000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {input : ShrincsGolf.Input images2752.sizes .sign} {h : Hash}
  {old : MachineState} {mark : Mark} {p : Place} {n b : Nat} {st : St}

/-- One block beyond the first matched pair. The new query can be
read from the state at seek without the intermediate HASH registers. -/
theorem to_ht2_parent (live : Live (initialState images2752 .sign input) h mark
      (inv (initialState images2752 .sign input) h mark) (n+1) (b+1) st old)
    (select : Digest.select mark st.1
      (h (SaltWire.index (initialState images2752 .sign input) h (2^25 - (n+1)))) = some p) :
    let entry := initialState images2752 .sign input
    ∃ tree d r u s t z v y x m w f k,
      Request region old d p n b .ht2 r ∧ Attached.Route.LowerCall.Loaded .ht2 h r u ∧
      TwoTips h .ht2 r u s t z v y ∧ PairEntry h .ht2 u y x m ∧
      Run h old m (1+k) ∧ LowerLeaf.Exact h m f 68 215 1 ∧
      Run h old f (1+k+1) ∧ 1+k+1 ≤ 570417 ∧ Returned h .ht2 r u m w f ∧
      f.pc = 0x4f2c ∧ Attached.Route.LowerCall.slots f = 1328199 ∧ f.getMem 0x2008 = HT3.word p.2.2.2.val ∧
      OwnerMatched.request m = TopHash.packet (storedWords .ht2 f) ∧
      ParentRead .ht2 h f ∧ Environment .ht2 f ∧ Keyed old f ∧ Data entry tree f mark ∧
      ∀ i, i < LowerLeaf.count .ht2 → Readback .ht2 h r u f i := by
  intro entry
  obtain ⟨tree,paid,d,r,u,s,t,z,v,y,x,m,k,_,_,_,_,_,req,_,_,path,lim,loaded,tips,pair,
    _,offers,index,env,key,here,_⟩ := to_ht2_pair live select
  obtain ⟨w,f,run,out⟩ := pair.returned tips
  obtain ⟨query,read⟩ := out.parent_read pair tips
  have keep := out.transfer pair tips
  exact ⟨tree,d,r,u,s,t,z,v,y,x,m,w,f,k,req,loaded,tips,pair,path,run,path.trans run.ring,
    Nat.add_le_add_right lim 1,out,out.pc,keep.slots_eq.trans offers,out.receipt.tree.trans index,
    query,read,keep.env env,key.trans (keyed_preserved keep.frame),
    here.move (fun q hq => keep.frame q (safe_words q hq)),fun _ hi => out.read pair tips loaded hi⟩

#print axioms to_ht2_parent
end Alias29.U2752.Signer.Scan.VisitData
