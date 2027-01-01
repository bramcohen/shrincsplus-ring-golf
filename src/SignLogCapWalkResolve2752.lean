import SignLogCapMenuResolve2752
import SignLogCapWalkWindow2752
import SignLogCapWalkDegree2752

/-! Charge the resolve window of SignLogCapMenuResolve2752.
See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.Signer.MenuMiss
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open LogCap.OwnerWalk (Leg)
open SignerLog.Scan.TargetStages.Issue.Menu.Front (first second firstCall secondCall)
open LogHeads.Bucket.Site.ChildInsert (Key CacheOK Frozen Silent Retained quarter_slot half_slot)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1400000

variable {s t entry : MachineState} {o i k j n : Nat} {q : Hash}

private theorem probePrice (q : Hash) (hj : j < 2) (hp : s.pc = pc (18+26*j))
    (run : Steps image s 2 2 t) : Leg q s t 0 2 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact first.charge q run (by rw [hp]; decide) (by rw [hp]; decide)
  · exact second.charge q run (by rw [hp]; decide) (by rw [hp]; decide)

private theorem launchPrice (q : Hash) (hj : j < 2) (hp : s.pc = pc (20+26*j))
    (run : Steps image s 15 15 t) : Leg q s t 0 15 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact firstCall.charge q run (by rw [hp]; decide) (by rw [hp]; decide)
  · exact secondCall.charge q run (by rw [hp]; decide) (by rw [hp]; decide)

theorem resolvePrice (r : Quarter o i k j n (header entry) s)
    (hp : s.pc = pc (18+26*j)) (hd : degree entry 1 ≤ 7)
    (frozen : Frozen entry s) (cache : CacheOK q entry s) :
    ∃ t, Leg q s t 8 276 ∧
      t.pc = pc (35+26*j) ∧ Hold o i s t ∧ CacheOK q entry t ∧ Retained s t ∧
      t.getMem (links o i k) = s.getMem (links o i k) ∧
      t.getMem (half o i k+56) = s.getMem (half o i k+56) ∧
      t.getMem (quarter o i j n + 56) ≠ 0 := by
  obtain ⟨a,ea,pa,ra,ha,ma⟩ := probeNonce r hp
  have pre := probePrice q r.hj hp ea
  have sa := Silent.same ma
  split at pa
  next miss =>
    obtain ⟨b,eb,pb,rb,hb,mb,saved,write⟩ := saveNonce ra pa
    have slot := quarter_slot r.ho r.hi r.hj r.hn
    have sb := Silent.link slot ((congrFun ma _).trans miss) write
    have fb := frozen.move (ha.trans hb).mem.frame r.ho
    obtain ⟨c,ec,ready,ret,hc,mc,left,right⟩ :=
      launchRows rb pb (by rw [fb.degree_eq]; exact hd)
    have sc := (sa.trans sb).trans (Silent.same mc)
    rw [fb.degree_eq] at ready
    obtain ⟨v,seg,out⟩ := MenuChain.prefixRun q ready
    have h := after_call r.cell ready.ports out
    let key := Key.quarterKey ⟨o,r.ho⟩ ⟨i,r.hi⟩ ⟨j,r.hj⟩ ⟨n,r.hn⟩
    have cold : ¬ key.live c := fun nz => nz ((sc.flags _ slot).trans miss)
    have link : key.linked entry c := by
      change extractWord32 (c.getMem (quarter o i j n + w 48)) 0 = _
      rw [MachineState.getMem,mc]
      exact saved
    have eq : MenuChain.spec q c (header entry) (serial o i j) (degree entry 1) n =
        key.value q entry := by
      have fc := fb.move hc.mem.frame r.ho
      have rows := fc.rows r.ho r.hi r.hj
      unfold MenuChain.spec
      rw [left,right,rows.1,show w 32 = (32 : Word) from rfl,rows.2]
      rfl
    rw [eq] at out
    obtain ⟨ok,flag,keep⟩ := (sc.cache cache).fill cold link out
    have call := launchPrice q r.hj pa (eb.trans ec)
    refine ⟨v,(pre.trans call).trans (MenuChain.charge_run q ready seg),out.pc.trans ret,
      ((ha.trans hb).trans hc).trans h,ok,sc.keep.trans keep,?_,?_,flag⟩
    · have apart : (quarter o i j n).toNat+64 ≤ (links o i k).toNat :=
        separate r.ho r.hi r.hk r.hj r.hn
      have lo := r.cell.span.2
      rw [out.frame (links o i k) (Or.inr (by omega)) (Or.inr apart)]
      exact (congrFun mc _).trans (mb.trans (congrFun ma _))
    · have apart := separate r.ho r.hi r.hk r.hj r.hn
      have room := (half_cell r.ho r.hi r.hk).span.1.2
      have lo := r.cell.span.2
      have a48 : (w 48).toNat = 48 := rfl
      have a56 : (56 : Word).toNat = 56 := rfl
      rw [BitVec.toNat_add_of_lt (by omega)] at apart
      rw [out.frame _ (Or.inr (by rw [BitVec.toNat_add_of_lt (by omega)]; omega))
        (Or.inr (by rw [BitVec.toNat_add_of_lt (by omega)]; omega))]
      exact sc.flags _ (half_slot r.ho r.hi r.hk)
  next hit =>
    exact ⟨a,pre.weaken (by decide) (by decide),pa,ha,sa.cache cache,sa.keep,congrFun ma _,congrFun ma _,
      fun eq => hit ((congrFun ma _).symm.trans eq)⟩

#print axioms resolvePrice
end Alias29.U2752.Signer.MenuMiss
