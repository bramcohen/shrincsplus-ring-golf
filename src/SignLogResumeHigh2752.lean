import SignLogResumeContinuation2752

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Keys (LogInv)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {j n k : Nat} {st : St} {p : Place} {f : Stage}

variable {tree : MachineState}

def retryMemory (entry : MachineState) (h : Hash) (tree : MachineState) : Invariant :=
  withMemory entry h (fun m => SavedPath.projection tree m ∧
    (∀ x : {a : Word // Outside a}, 0xff6000 ≤ x.val.toNat → m x = entry.getMem x.val) ∧
    (∀ x : {a : Word // Outside a}, x.val = 16 ∨ x.val = 24 → m x = entry.getMem x.val))

theorem Live'.resume_high (live : Live' entry h mark (retryMemory entry h tree) (n+1) (k+1) st s)
    (pc : t.pc = 0x1450) (state : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a → t.getMem a = s.getMem a)
    (low : ∀ q : Word, q = 16 ∨ q = 24 → t.getMem q = s.getMem q)
    (saved : SavedPath.Data tree t) (ok : Both ((p,f)::st.1) t) (hn : 0 < n) (hk : 0 < k) :
    ∃ v st', ExitLink image h t v 32 ∧
      Live' entry h mark (retryMemory entry h tree) n k st' v ∧ st'.1 = (p,f)::st.1 := by
  let a := h (SaltWire.index entry h (2^25 - (n+1)))
  let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
  have run := retry_steps' pc state (by omega) (Nat.sub_le _ _) ix
  have logt : LogInv next.1 (tested (resumed (atResume t)) (2^25 - n)) := by
    apply ok.log.frame
    intro i hi
    apply resumed_mem (atResume t)
    right
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have bound := live.1.fuel.2
  have d : Saved entry h t := (saved_iff.mp live.1.tables.1).1.keep keep
  have data : ResumeData entry h mark (retryMemory entry h tree) n k next t := by
    refine ⟨?_, ?_, d.message, d.lo, d.hi, ?_, ?_, ?_⟩
    · change ((p,f)::st.1).length + k = 26
      rw [List.length_cons]
      have := live.1.length
      omega
    · intro i hi
      change Function.update st.2 (Refresh.pos (2^25) n) a i = _
      by_cases same : i = Refresh.pos (2^25) n
      · rw [same, Function.update_self]
        rfl
      · rw [Function.update_of_ne same]
        have ne : i.val ≠ 2^25 - (n+1) := fun e => same (Fin.ext e)
        exact live.1.tape i (by omega)
    · intro i hi
      refine Eq.trans ?_ (live.1.target.table i hi)
      unfold MachineState.getWord32
      rw [keep _ (.inr ?_)]
      rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)]
      omega
    · intro x
      rw [keep _ (.inl (by split <;> decide))]
      exact live.1.target.tokens x
    · intro m eq
      refine ⟨⟨t,d,ok.bitmap,eq⟩,?_,?_,?_⟩
      rotate_left
      · intro x hx
        exact (eq x (.inr (by omega))).trans
          ((keep x.val (.inr hx)).trans (live.1.tables.2.2.1 x hx))
      · intro x hx
        have lt : x.val.toNat < 4096 := by rcases hx with e|e <;> rw [e] <;> decide
        exact (eq x (.inl lt)).trans ((low x.val hx).trans (live.1.tables.2.2.2 x hx))
      apply (SavedPath.stable tree).keep (Bitmap.mem t) _ (SavedPath.projected.mpr saved)
      intro q hq
      have hr := SavedPath.retained _ hq
      unfold Retained at hr
      exact eq q (.inr (by omega))
  exact ⟨_,next,ExitLink.steps run,
    ⟨data.live state (fun _ => rfl) paid ix ⟨hn,by omega⟩ hk,logt⟩,rfl⟩

variable {u w : MachineState} {a : BitVec 256} {b : ℕ}

theorem HT2Entry.resume_path_high (hit : HT2Entry entry h st s u w n k a p)
    (live : Live' entry h mark (retryMemory entry h tree)
      (n+1) (k+1) st s)
    (path : FailurePrefix h w f b) (hn : 0 < n) (hk : 0 < k) :
    ∃ t y, ExitLink image h w t b ∧
      Live' entry h mark (retryMemory entry h tree) n k y t ∧
      y.1 = (p,f)::st.1 := by
  obtain ⟨t,j,link,room,pc,fr,kept⟩ := path.path
  have data : SavedPath.Data tree s := SavedPath.projected.mp live.1.tables.2.1
  have dt : SavedPath.Data tree t :=
    (hit.output.saved (hit.decoded.saved data)).transfer kept
  have d := hit.retryData live (records_withMemory _ _ _) fr
  have len := live.1.length
  have site : FailureAt' t p f := ⟨pc,hit.savedFor fr f⟩
  obtain ⟨l,le,v,run,done,stack,both,frame⟩ := write site d.stack d.both (by omega)
  have saved : SavedPath.Data tree v := by
    apply dt.transfer
    intro q hq
    refine frame q fun mem => ?_
    have band := region_band mem
    have hr := SavedPath.retained _ hq
    unfold Retained at hr
    omega
  have paid : (v.getMem 0x18d8).toNat + k = 26 := by
    rw [frame _ (fun e => absurd (region_band e) (by decide))]
    exact d.paid
  have ix : v.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n) :=
    (frame _ (fun e => absurd (region_band e) (by decide))).trans d.counter
  have low : ∀ q : Word, q = 16 ∨ q = 24 → v.getMem q = s.getMem q := by
    intro q hq
    rcases hq with rfl|rfl <;>
      refine (frame _ (fun e => absurd (region_band e) (by decide))).trans
        ((fr.mem _ (.inr (.inr (by decide)))).trans
        ((hit.output.frame _ ⟨.inl (by decide),by decide⟩).trans
        ((hit.decoded.memory _ ⟨by unfold Alias29.Images.Fields.Outside; decide,by decide⟩).trans
        ((reply_frame s a).mem _ ⟨by decide,by decide,.inl (by decide)⟩))))
  obtain ⟨z,next,restore,again,hist⟩ := live.resume_high done stack paid ix
    (fun q w => (frame _ (retry_out w)).trans (d.keep q w)) low saved both hn hk
  exact ⟨z,next,((link.trans (ExitLink.steps run)).trans restore).weaken (by omega),again,hist⟩

end Alias29.U2752.SignerLog.Scan
