import SignLogIndexedDecode2752
import SignLogCapHT2Row2752
import SignLogHigh2752
import SignLogRetryHandoff2752
import SignMenuRoutePath

/-! See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open SignerLog (image sub)
open SignerLog.Scan (ht2_band ht3_run retry_top retryExtra legacy_initial)
open Uniform2752.Loop (History)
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

variable {entry tree s t u v : MachineState} {p : Place} {n k i j : ℕ} {h : Hash}
    {mark : Mark} {fs : History Place} {a : BitVec 256}

theorem decoded_height (pay : Paying s t i a p)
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

theorem decoder_match (pc : t.pc = 0x13c0) (base : t.getReg .x2 = 0x18d0)
    (run : Steps image t 310 424 u) : Steps Signer.image t 310 424 u := by
  obtain ⟨w,old,_⟩ := Stores.to_attached pc base
  rw [Stores.attached_eq' pc base run,← Stores.attached_eq pc base old]
  exact old

theorem ScanAt.initial_request (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (live : ScanAt entry tree h mark fs i j s)
    (init : entry = initialState legacy2752 .sign input)
    (pay : Paying s t i a p) (run : Steps image t 310 424 u)
    (hit : AttachedEntry entry h s u n k a p) (out : HT3.Output p.2.2.2.val u v)
    (path : HT3.PathFrame u v) :
    Request retryExtra s u p n k .ht2 v := by
  have high : Stores.Menu.High (initialState legacy2752 .sign input) s := by
    rw [← init]
    exact live.carry.high
  have base := (pay.keep .x2 (by decide)).trans live.target.state
  have old := decoder_match pay.pc base run
  have highT : Stores.Menu.High (initialState legacy2752 .sign input) t := by
    refine high.trans ?_
    intro x hx
    apply pay.outside
    refine ⟨?_,?_,.inr (by omega)⟩ <;> rintro rfl <;> exact absurd hx (by decide)
  have pars := Stores.Menu.Parameters.of_loaded input (high.trans (.of_keeps hit.protectedMemory))
    (Stores.Menu.Degrees.from_loaded input highT pay.pc base old)
  have data : SavedPath.Data tree s := live.carry.path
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

theorem ht2_counts_word (hit : AttachedEntry entry h s u n k a p) (out : HT3.Output p.2.2.2.val u v)
    (x : Word) (lo : 0x10000 ≤ x.toNat) (hi : x.toNat < 0x40000) :
    v.getMem x = s.getMem x := by
  have range := And.intro lo hi
  refine (out.frame x ?_).trans ((hit.memory x ?_).trans ((reply_frame s a).mem x ?_))
  · refine ⟨.inl (by omega), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd range (by decide)
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd range (by decide)
  · refine ⟨?_, ?_, .inr (by omega)⟩ <;> rintro rfl <;> exact absurd range (by decide)


theorem ScanAt.launch (input : ShrincsGolf.Input sub.sizes .sign)
    (d : ScanAt entry tree h mark fs i j s) (init : entry = initialState sub .sign input)
    (sel : Phys.selectPhys mark fs a = some p) (pay : Paying s t i a p) :
    ∃ u w z c, Steps image t z c w ∧ z ≤ 5833 ∧ c ≤ 6058 ∧
      Request extra s u p (2^25-(i+1)) (26-(j+1)) .ht2 w ∧ HasCounts w := by
  obtain ⟨u,decode,hit⟩ := d.attached sel pay
  obtain ⟨v,l,c,walk,len,cap,out,path⟩ := ht3_run hit d.carry.path.children d.carry.path.table.top
  refine ⟨u,v,_,_,decode.trans walk,by omega,by omega,
    d.initial_request input (init.trans (legacy_initial input)) pay decode hit out path,?_⟩
  exact allCounts.preserve d.carry.counts fun x hx => ht2_counts_word hit out x hx.bounds.1 hx.bounds.2

theorem Pay.launch (input : ShrincsGolf.Input sub.sizes .sign)
    (d : Pay entry tree h mark i j t) (init : entry = initialState sub .sign input) :
    FixedSegment image h (LaunchHT2 entry tree h mark i j) t 0 3075642 := by
  obtain ⟨fs,s,p,scan,sel,pay⟩ := d
  obtain ⟨u,w,z,c,run,_,cost,req,tab⟩ := scan.launch input init sel pay
  have ready : LaunchHT2 entry tree h mark i j w := ⟨fs,s,u,p,scan,sel,req,tab⟩
  exact (FixedSegment.steps run (.next ready)).weaken le_rfl (by omega)

#print axioms decoded_height
#print axioms decoder_match
#print axioms ScanAt.initial_request
#print axioms ht2_counts_word
#print axioms ScanAt.launch
#print axioms Pay.launch
end Alias29.U2752.LogCap
