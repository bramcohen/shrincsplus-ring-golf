import SignLogA5Rows2752
import SignLogA5Menu2752
import SignLogRingTwinClear2752

/-! The same clear endpoints carry both traces and the live retry words.
See SignLogA5Rows2752.md and SignLogA5Install2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.RingMeta (Ordinary item capAt)
open Uniform2754.Calls (cap cost fixed Width exactCosts)
open Alias29.U2752.SignerLog.Scan.TargetStages (Metadata metadata_run)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {s t : MachineState} {d : Nat}


open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Quiet GoodBlocks)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix ownerStop)
open Uniform2752.Digest (Place)

def ExtraFrame (s t : MachineState) : Prop :=
  ∀ q : Word, q.toNat < 4096 ∨ (0x58200 ≤ q.toNat ∧ q.toNat ≤ 0x582d0) ∨
    0x800000 ≤ q.toNat → t.getMem q = s.getMem q

theorem ExtraFrame.trans {u : MachineState} (f : ExtraFrame s t) (g : ExtraFrame t u) :
    ExtraFrame s u := fun q hq => (g q hq).trans (f q hq)

def RowTrace (h : Hash) (p : Place) (d : ℕ) (s t : MachineState) : Prop :=
  ∃ i, GoodBlocks h ownerStop (.leaf p) s t i (price d 44) ∧ i ≤ price d 44 + 32853187

theorem RowTrace.extendDry {h : Hash} {p : Place} {u : MachineState} {i : ℕ}
    (rows : RowTrace h p d s t) (path : Prefix SignerLog.image h ownerStop t u i)
    (dry : TracePrefix h ownerStop t u i []) :
    ∃ j, GoodBlocks h ownerStop (.leaf p) s u j (price d 44) ∧
      j ≤ price d 44 + 32853187 + i := by
  obtain ⟨n,trace,le⟩ := rows
  exact ⟨n+i,by simpa only [Nat.add_zero] using trace.trans (GoodBlocks.dry path dry),
    Nat.add_le_add_right le i⟩

private theorem safeRetryWord {a : Word} (ha : RetryWord a) : Safe a := by
  rcases ha with small|high
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Safe <;> decide
  · unfold Safe; omega

private theorem copyStorageWord (out : Row2.Output s t d) (hi : d ≤ 6)
    (a : Word) (ha : InputStorage a) : t.getMem a = s.getMem a := by
  have cap : 8*2^d ≤ 512 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hi
    omega
  apply out.other
  intro w
  have := w.bounds cap
  unfold InputStorage PathStorage Storage at ha
  omega


attribute [local irreducible] price

-- SignLogOwnerDeepReplay2752.md
theorem rowsTracedWithCopy {p : Place} {v u : MachineState} {k : ℕ} (h : Hash) (lo : 4 ≤ d) (hi : d ≤ 6)
    (pre : Metadata h s v k) (hdr : RowHeader v p) (rows : Stamped h v u (price d 44) (allowance 44 (price d 44)))
    (here : u.pc = pc 218) (out : Start d 1 u) (frame : Frame v u) :
    ∃ t, Charge h s t (price d 44) 32853187 ∧ AtClear d s t ∧ Row2.Output u t d ∧
      ExtraFrame s t ∧ RowTrace h p d s t ∧ Quiet h u t (457+80*2^d) := by
  have r := pre.data
  have first := Quiet.ofSteps pre.steps pre.prefixRun
  obtain ⟨work,aligned,bound⟩ := out.short
  obtain ⟨t,copy,result⟩ := Row2.LogCharge.quietCopy h here out.state out.height lo hi work aligned bound
  have path := (first.bill.trans rows.bill).trans copy.bill
  rw [Nat.zero_add,Nat.add_zero] at path
  have budget : k + allowance 44 (price d 44) + (457+80*2^d) ≤ 32853187 := by
    have := pre.bound
    have := price_bound lo hi
    have := (Row2.height_bounds lo hi).2
    unfold allowance
    omega
  have low (a : Word) (la : 4192 ≤ a.toNat) (ua : a.toNat < 5552) :
      t.getMem a = v.getMem a :=
    (result.keep hi a (.inr (.inr (by omega)))).trans (frame a (by unfold Safe; omega))
  refine ⟨t,path.weaken budget,⟨⟨result.pc,result.state,?_,result.owners,?_,?_,?_,u,result⟩,?_,?_,?_⟩,result,?_,?_,copy⟩
  · rw [result.keep hi 4376 (Or.inr (Or.inr (by decide))), out.height]
  · intro a ha
    exact (result.keep hi a (.inl ha)).trans ((frame a (safeRetryWord ha)).trans (r.retry a ha))
  · intro a ha
    have ok : Safe a := by unfold Bitmap.Region at ha; unfold Safe; omega
    exact (result.keep hi a (.inr (.inl ha))).trans ((frame a ok).trans (r.history a ha))
  · intro a la ua
    have ne (v : Word) (lt : v.toNat < 0x18d0) : a ≠ v := by intro he; subst a; omega
    exact (result.keep hi a (.inr (.inr ua))).trans ((frame a (by unfold Safe; omega)).trans
      (r.outside a (ne _ (by decide)) (ne _ (by decide)) (.inr (by omega))))
  · intro a la ua
    refine (low a la (by omega)).trans (r.outside a ?_ ?_ (.inl ua))
    · rintro rfl; exact absurd la (by decide)
    · rintro rfl; exact absurd la (by decide)
  · intro i hi
    have := Stores.RingMeta.slot_nat hi
    exact (low _ (by omega) (by omega)).trans (r.saved i hi)
  · intro a ha
    refine (copyStorageWord result hi a ha).trans ((frame a ?_).trans (r.outside a ?_ ?_ ?_))
    · unfold InputStorage PathStorage Storage at ha; unfold Safe; omega
    · rintro rfl; exact absurd ha (by unfold InputStorage PathStorage Storage; decide)
    · rintro rfl; exact absurd ha (by unfold InputStorage PathStorage Storage; decide)
    · unfold InputStorage PathStorage Storage at ha; omega

  · intro a ha
    have cap := (Row2.height_bounds lo hi).2
    have last : t.getMem a = u.getMem a := by
      apply result.other
      intro w
      have := w.bounds cap
      omega
    refine last.trans ((frame a (by unfold Safe; omega)).trans (r.outside a ?_ ?_ (by omega)))
    · rintro rfl; exact absurd ha (by decide)
    · rintro rfl; exact absurd ha (by decide)
  · obtain ⟨i,trace,le⟩ := rows.priced p hdr
    have beginPath : GoodBlocks h ownerStop (.leaf p) s v k 0 :=
      .dry first.dry.1 first.dry.2
    have endPath : GoodBlocks h ownerStop (.leaf p) u t (457+80*2^d) 0 :=
      .dry copy.dry.1 copy.dry.2
    refine ⟨_,?_,by omega⟩
    simpa only [Nat.zero_add,Nat.add_zero] using (beginPath.trans trace).trans endPath

theorem rowsTraced {p : Place} {v u : MachineState} {k : ℕ} (h : Hash) (lo : 4 ≤ d) (hi : d ≤ 6)
    (pre : Metadata h s v k) (hdr : RowHeader v p) (rows : Stamped h v u (price d 44) (allowance 44 (price d 44)))
    (here : u.pc = pc 218) (out : Start d 1 u) (frame : Frame v u) :
    ∃ t, Charge h s t (price d 44) 32853187 ∧ AtClear d s t ∧ Row2.Output u t d ∧
      ExtraFrame s t ∧ RowTrace h p d s t := by
  obtain ⟨t,path,clear,output,extra,trace,_⟩ :=
    rowsTracedWithCopy h lo hi pre hdr rows here out frame
  exact ⟨t,path,clear,output,extra,trace⟩

#print axioms rowsTracedWithCopy
#print axioms ExtraFrame.trans
#print axioms rowsTraced
end Alias29.U2752.Signer.Scan.RingRows.LogCharge

namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open Alias29.U2752.SignerLog.Scan.TargetStages (metadata_run)
open Alias29.U2752.SignerLog.Scan (Seeded)
open Stores.RingMeta (SameInputs digitAt)
open Alias29.U2752.SignerLog.Scan.TargetStages (RingFields)
open LogCharge (ExtraFrame RowTrace rowsTraced blocks_price)
attribute [local irreducible] price

open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Quiet good goodTrans)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (ownerStop)
open Uniform2752.Digest (Place)
theorem clearTraced (h : Hash) {p : Place} (pos : (s.getMem 4320).toNat = Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p) {entry : MachineState} (l : Entry d s) (r : Entry d t)
    (lo : 4 ≤ d) (hi : d ≤ 6) (eq : SameInputs s t) (guard : t.getByte 5166 = s.getByte 5166)
    (seed : Seeded entry s) (other : Seeded entry t) (legal : Legal d s)
    (digit : (s.getByte (digitAt 45)).toNat ≤ 13) :
    ∃ u v, Cleared h d s t u v ∧ ExtraFrame s u ∧ ExtraFrame t v ∧ (∀ k, RingFields k u) ∧ RowTrace h p d s u ∧ RowTrace h p d t v := by
  obtain ⟨a,i,first⟩ := metadata_run l.pc h
  obtain ⟨b,j,second⟩ := metadata_run r.pc h
  have start := LogCharge.initial first.data l.state l.height lo hi
  have next := LogCharge.initial second.data r.state r.height lo hi
  have common := Common.start eq guard seed other first.data second.data
  obtain ⟨x,y,rows,left,right,bounds⟩ := descendStamped h 44 (by decide) start next first.data.entry second.data.entry
    common (fun ne => (ne rfl).elim)
  have pos2 : (t.getMem 4320).toNat = Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p := by rw [eq.packedPos,pos]
  rw [blocks_price first.data l.caps 44 le_rfl] at left right
  obtain ⟨u,lu,cu,ou,extra,physical⟩ := rowsTraced h lo hi first (installedHeader first.data pos) left rows.pc rows.l rows.frame
  obtain ⟨v,rv,cv,ov,otherFrame,trace⟩ := rowsTraced h lo hi second (installedHeader second.data pos2) right rows.other rows.r rows.frame'
  have ok := coverage legal hi l.caps first.data
  have copied := (bounds ⟨ok,lastDigit digit first.data,fun ne => (ne rfl).elim⟩).copy
  exact ⟨u,v,⟨lu,rv,cu,cv,x,y,rows.copied ok ou ov⟩,extra,otherFrame,
    fun k => copied.fields k ou.field ou.sibling,physical,trace⟩

#print axioms clearTraced
end Alias29.U2752.Signer.Scan.RingRows.Twin
