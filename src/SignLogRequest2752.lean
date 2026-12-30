import LegacyImages2752
import SignLogHigh2752
import SignLogRetryHandoff2752
import SignMenuRoutePath

/-! See docs/reduction/SignLogHigh2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Attached.Route (Request height index_word)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {entry tree s t u v : MachineState} {p : Place} {n k : ℕ} {h : Hash}
    {mark : Mark} {st : St} {a : BitVec 256}

private theorem decoded_height (pay : Paying s t (2^25 - (n+1)) a p)
    (base : t.getReg .x2 = 0x18d0) (run : Steps Signer.image t 310 424 u) :
    u.getMem 4376 = (height p).value := by
  rw [Stores.attached_eq pay.pc base run]
  let d := Stores.pay.res.toState (Stores.save.res.toState t)
  let z := Images.Fields.suffix0 0x16dc d
  have code : Images.Fields.Here Signer.image 0x16dc :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have ret := (Images.Fields.part0 code d rfl).2
  have x2 : z.getReg .x2 = d.getReg .x2 := congrArg (fun x => x.2.1) ret.2
  have state : z.getReg .x2 = 0x18d0 := x2.trans base
  have keep : (Stores.profile.res.toState z).getMem 4376 = z.getMem 4376 := by
    apply Result.toState_getMem_frame
    simp only [Stores.profile.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl) <;> simp only [Addr.eval,E.eval,state] <;> decide
  refine keep.trans ?_
  change 6#64 - ((if BitVec.ult (t.getReg .x16) 960 then 1 else 0) +
    (if BitVec.ult (t.getReg .x12) 312 then 1 else 0)) = _
  simp only [pay.args.column,pay.args.row,BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : p.2.1.val < 2^64),
    Nat.mod_eq_of_lt (by omega : p.2.2.2.val < 2^64),
    show (960 : Word).toNat = 960 from rfl,show (312 : Word).toNat = 312 from rfl,height]
  split_ifs <;> rfl

private theorem decoder_match (pc : t.pc = 0x13c0) (base : t.getReg .x2 = 0x18d0)
    (run : Steps image t 310 424 u) : Steps Signer.image t 310 424 u := by
  obtain ⟨w,old,_⟩ := Stores.to_attached pc base
  rw [Stores.attached_eq' pc base run,← Stores.attached_eq pc base old]
  exact old

theorem initial_request (input : ShrincsGolf.Input images2752.sizes .sign)
    (live : Live' entry h mark (scanMemoryPlus entry h tree) (n+1) (k+1) st s)
    (init : entry = initialState images2752 .sign input)
    (pay : Paying s t (2^25 - (n+1)) a p) (run : Steps image t 310 424 u)
    (hit : AttachedEntry entry h s u n k a p) (out : HT3.Output p.2.2.2.val u v)
    (path : HT3.PathFrame u v) :
    Request retryExtra s u p n k .ht2 v := by
  have high : Stores.Menu.High (initialState legacy2752 .sign input) s := by
    have source : entry = initialState legacy2752 .sign input :=
      init.trans ((initial_sign_eq input).symm.trans (legacy_initial input))
    rw [← source]
    exact loaded_high live
  have base := (pay.keep .x2 (by decide)).trans live.1.target.state
  have old := decoder_match pay.pc base run
  have highT : Stores.Menu.High (initialState legacy2752 .sign input) t := by
    refine high.trans ?_
    intro x hx
    apply pay.outside
    refine ⟨?_,?_,.inr (by omega)⟩ <;> rintro rfl <;> exact absurd hx (by decide)
  have pars := Stores.Menu.Parameters.of_loaded input (high.trans (.of_keeps hit.protectedMemory))
    (Stores.Menu.Degrees.from_loaded input highT pay.pc base old)
  have data : SavedPath.Data tree s := SavedPath.projected.mp live.1.tables.2.1
  have f := retry_top out path
  have extra (x : Word) (hx : retryExtra x) : u.getMem x = s.getMem x := by
    rcases hx with ((b|b)|low|pack)|⟨i,hi,rfl⟩
    · exact hit.heap_frame x (by omega) (by omega)
    · exact hit.keep x (.inl (.inr (by omega)))
    · rcases low with rfl|rfl <;>
        exact (hit.memory _ ⟨by unfold Images.Fields.Outside; decide,by decide⟩).trans
          ((reply_frame s a).mem _ ⟨by decide,by decide,.inl (by decide)⟩)
    · exact SignerLog.Scan.decode_pack hit x pack
    · have log := f (BitVec.ofNat 64 (0x58200 + 8*i)) (.inr (.inr (.inl (.inr ⟨i,hi,rfl⟩))))
      refine log.symm.trans (ht2_band hit out _ ?_ ?_) <;>
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] <;> omega
  have loaded : Attached.Route.Saved retryExtra s u p n k u :=
    ⟨⟨hit.base,hit.paid,fun _ => hit.counter,hit.row,hit.pair,hit.bit,hit.keep⟩,
      extra,fun _ _ => rfl,hit.coords,decoded_height pay base old,pars,(hit.saved data).table⟩
  refine ⟨loaded.move f out.base,out.pc,out.link,?_,out.pad,out.path⟩
  rw [index_word f]
  exact out.index

theorem request_run (input : ShrincsGolf.Input images2752.sizes .sign)
    (live : Live' entry h mark (scanMemoryPlus entry h tree) (n+1) (k+1) st s)
    (init : entry = initialState images2752 .sign input)
    (sel : Phys.selectPhys mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p) :
    ∃ u w j c, Steps image t j c w ∧ j ≤ 5833 ∧ c ≤ 6058 ∧
      HT2Entry entry h st s u w n k a p ∧ Request retryExtra s u p n k .ht2 w := by
  have data : SavedPath.Data tree s := SavedPath.projected.mp live.1.tables.2.1
  obtain ⟨u,decode,hit⟩ := live.1.attached' sel pay
  obtain ⟨v,l,c,walk,len,cap,out,path⟩ := ht3_run hit data.children data.table.top
  refine ⟨u,v,_,_,decode.trans walk,by omega,by omega,
    ⟨hit,out,path,live.2.frame ?_⟩,initial_request input live init pay decode hit out path⟩
  intro i hi
  apply ht2_band hit out <;> rw [BitVec.toNat_ofNat] <;> omega

end Alias29.U2752.SignerLog.Scan.TargetStages
