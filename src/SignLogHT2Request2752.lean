import SignLogSavedHT22752
import SignMenuPayload2752
import SignMenuRoutePath

/-! A paid failure-log scan reaches the HT2 request with the
height, menu parameters and retained words of the decoded state.
The two images agree on the decoder endpoint. Only the frame
of the original HT3 walk is needed to transfer the request. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.Contest Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.U2752.Signer.Scan
open Attached.Route
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t u v w : MachineState} {h : Hash} {n k : Nat} {A : Word → Prop}
    {mark : Mark} {p : Place} {a : BitVec 256} {inv : Invariant} {st : St}

/-- Both original bitmap tests pass on a physically selected digest.
The implication only goes from selection by the full history. -/
theorem selected {fs : Loop.History Place} (sel : Phys.selectPhys mark fs a = some p) :
    Digest.select mark fs a = some p := by
  obtain ⟨pick,clear⟩ := Phys.selectPhys_some sel
  refine (Digest.select_iff _ _ _ _).mpr ⟨pick,?_⟩
  rintro ⟨⟨place,stage⟩,mem,blocked⟩
  apply clear
  refine ⟨(place,stage),mem,?_⟩
  cases stage <;> simp [Digest.excludes,PhysSelect.addrEq] at blocked ⊢ <;> assumption

/-- Use the exact 310-step decoder state, without assuming that
the old and new images agree outside the relevant instructions. -/
theorem decode_same (pc : t.pc = 0x13c0) (base : t.getReg .x2 = 0x18d0)
    (run : Steps Signer.image t 310 424 u) : Steps image t 310 424 u := by
  obtain ⟨y,path,_⟩ := Stores.to_attached' pc base
  have eq := (Stores.attached_eq pc base run).trans (Stores.attached_eq' pc base path).symm
  rw [eq]
  exact path

theorem transfer_request (support : ∀ x, A x → Retained x)
    (prev : Request A s u p n k .ht2 v)
    (old : HT3.Output p.2.2.2.val u v) (out : HT3.Output p.2.2.2.val u w) :
    Request A s u p n k .ht2 w := by
  have left := Frame.top support old
  have right := Frame.top support out
  have same : Frame A v w := fun x hx => (right x hx).trans (left x hx).symm
  refine ⟨prev.toSaved.move same out.base,out.pc,out.link,?_,out.pad,out.path⟩
  rw [index_word right]
  exact out.index

theorem Live'.request (live : Live' entry h mark inv (n+1) (k+1) st s)
    (support : ∀ x, A x → Retained x) (input : ShrincsGolf.Input sub.sizes .sign)
    (high : Stores.Menu.High (initialState sub .sign input) s)
    (select : Phys.selectPhys mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p) (heap : HT3.Children s) :
    ∃ u w j c, Steps image t j c w ∧ j ≤ 5833 ∧ c ≤ 6058 ∧
      HT2Entry entry h st s u w n k a p ∧ Request A s u p n k .ht2 w := by
  rw [initial_sign_eq input] at high
  obtain ⟨u,v,_,_,_,_,_,hit,old,run,table,_,prev⟩ :=
    begin_requests_framed support live.1 input high (selected select) pay heap
  have base := (pay.keep .x2 (by decide)).trans live.1.target.state
  have decode := decode_same pay.pc base run
  obtain ⟨w,j,c,walk,bound,cost,out,path⟩ :=
    HT3.to_ht2_framed_of_code ht3_code hit.pc hit.base p.2.2.2.isLt
      hit.coords.row hit.coords.cursor (hit.heap heap) table.top
  refine ⟨u,w,_,_,decode.trans walk,by omega,by omega,⟨hit,out,path,live.2.frame ?_⟩,
    transfer_request support prev old out⟩
  intro i hi
  apply ht2_band hit out <;> rw [BitVec.toNat_ofNat] <;> omega

open PaidSign (Piece)
open Stores.Menu (payloadMemory payload_iff)

variable {tree : MachineState} {input : ShrincsGolf.Input sub.sizes .sign}

local notation "start" => (initialState sub Program.sign input)
local notation "saved" => withMemory start h
  (fun m => SavedPath.projection tree m ∧ payloadMemory start m)

/-- Recover both prerequisites of a request from a single live state. -/
theorem Live'.saved_request (live : Live' start h mark saved (n+1) (k+1) st s)
    (support : ∀ x, A x → Retained x) (select : Phys.selectPhys mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p) :
    ∃ u w j c, Steps image t j c w ∧ j ≤ 5833 ∧ c ≤ 6058 ∧
      HT2Entry start h st s u w n k a p ∧ Request A s u p n k .ht2 w ∧
      SavedPath.Data tree u ∧ SavedPath.Data tree w ∧
      Bitmap.inv st.1 (Bitmap.mem w) ∧ Coordinates.Limits w := by
  have data := SavedPath.projected.mp live.1.tables.2.1
  have high := payload_iff.mp live.1.tables.2.2
  obtain ⟨u,w,j,c,path,len,cap,hit,req⟩ :=
    live.request support input high select pay data.children
  have dec := hit.decoded.saved data
  exact ⟨u,w,j,c,path,len,cap,hit,req,dec,hit.output.saved dec,
    hit.records live (records_withMemory _ _ _)⟩

/-- Charge the scan once. The remaining piece starts at the actual
HT2 request with the saved heap, menu parameters and history. -/
theorem paidOnly_of_requests {loop : PaidLoop St (BitVec 256)}
    (support : ∀ x, A x → Retained x)
    (rest : ∀ n k st s, Live' start h mark saved (n+1) (k+1) st s →
      let i := 2^25 - (n+1)
      let a := h (SaltWire.index start h i)
      ∀ p, Phys.selectPhys mark st.1 a = some p → 1 ≤ loop.charge n k st a ∧
        ∀ t, Paying s t i a p → ∀ u v j c, Steps image t j c v → j ≤ 5833 → c ≤ 6058 →
          HT2Entry start h st s u v n k a p → Request A s u p n k .ht2 v →
          SavedPath.Data tree u → SavedPath.Data tree v →
          Bitmap.inv st.1 (Bitmap.mem v) → Coordinates.Limits v →
          Piece image h (after' start h mark saved n k (loop.visit n k st a)) v (loop.charge n k st a - 1)) :
    PaidOnly' start h mark saved loop := by
  intro n k st s live i a p sel
  obtain ⟨fee,tail⟩ := rest n k st s live p sel
  refine ⟨fee, ?_⟩
  intro t pay
  obtain ⟨u,v,j,c,run,len,cap,hit,req,dec,data,bits,limits⟩ := live.saved_request support sel pay
  obtain ⟨_,done⟩ := tail t pay u v j c run len cap hit req dec data bits limits
  exact ⟨_,.steps run done⟩

#print axioms Live'.saved_request
#print axioms paidOnly_of_requests
#print axioms selected
#print axioms decode_same
#print axioms transfer_request
#print axioms Live'.request
end Alias29.U2752.SignerLog.Scan
