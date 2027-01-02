import SignLogCapMenuResolve2752
import SignLogCapWalkWindow2752
import SignLogCapWalkDegree2752
import SignLogCapMenuIndex2752
import SignLogCapMenuHalf2752
import SignLogCapMenuFill2752

namespace Alias29.U2752.Signer.MenuMiss
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 17000
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open LogCap.OwnerWalk (Leg)
open SignerLog.Scan.TargetStages.Issue.Menu.Front (first second firstCall secondCall)
open LogHeads.Bucket.Site.ChildInsert (Key CacheOK Frozen Silent Retained quarter_slot half_slot)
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
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open LogCap.OwnerWalk (Leg)
open SignerLog.Scan.TargetStages.Issue.Menu.Front (first second)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Silent Retained half_slot)
variable {s t entry : MachineState} {o i k j n : Nat} {q : Hash} {hdr : Word}

private theorem indexPrice (q : Hash) (hj : j < 2) (hp : s.pc = pc (9+26*j))
    (run : Steps image s 9 12 t) : Leg q s t 0 12 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact first.charge q run (by rw [hp]; decide) (by rw [hp]; decide)
  · exact second.charge q run (by rw [hp]; decide) (by rw [hp]; decide)

theorem quarterPrice (r : Live o i k (header entry) s) (hp : s.pc = pc (9+26*j))
    (hj : j < 2) (key : nonce entry k j = n) (hn : n < 5) (hd : degree entry 1 ≤ 7)
    (frozen : Frozen entry s) (cache : CacheOK q entry s) (cold : s.getMem (half o i k+56) = 0) :
    ∃ t, Leg q s t 8 288 ∧
      t.pc = pc (35+26*j) ∧ Hold o i s t ∧ CacheOK q entry t ∧ Retained s t ∧
      t.getMem (links o i k) = replaceWord32 (s.getMem (links o i k)) j
        ((quarter o i j n).truncate 32) ∧ t.getMem (half o i k+56) = 0 ∧
      t.getMem (quarter o i j n+56) ≠ 0 := by
  obtain ⟨a,ea,pa,key',ha,ma⟩ := load hp r hj
  rw [frozen.nonce_eq r.hk hj,key] at key'
  obtain ⟨eb,pb,pos,dst,key'',hb,mb⟩ := index pa (r.keep ha) hj key'
  have g := ha.trans hb
  have qtr : Quarter o i k j n (header entry) ((update j).toState a) :=
    ⟨r.keep g,pos,dst,key'',hj,hn⟩
  have slot := half_slot r.ho r.hi r.hk
  have silent := (Silent.same ma).trans
    (Silent.link slot ((congrFun ma _).trans cold) (indexOther (r.keep ha) hj))
  obtain ⟨t,seg,pt,ht,ok,keep,out,flag,live⟩ :=
    resolvePrice qtr pb hd (frozen.move g.mem.frame r.ho) (silent.cache cache)
  refine ⟨t,(indexPrice q hj hp (ea.trans eb)).trans seg,pt,g.trans ht,ok,
    silent.keep.trans keep,out.trans (mb.trans ?_),flag.trans ((silent.flags _ slot).trans cold),live⟩
  rw [MachineState.getMem,ma]
  rfl
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (Key CacheOK Frozen Silent Retained quarterValue)
variable {s t entry : MachineState} {o i k j n : Nat} {q : Hash} {hdr x y : Word}

theorem halfPrice (r : Live o i k (header entry) s) (hp : s.pc = pc 61)
    (hd : degree entry 0 ≤ 7) (frozen : Frozen entry s) (cache : CacheOK q entry s)
    (cold : s.getMem (half o i k+56) = 0)
    (points : Points o i k s (left entry o i k) (right entry o i k))
    (live : ∀ e : Fin 2, nonce entry k e < 5 ∧
      s.getMem (quarter o i e (nonce entry k e)+56) ≠ 0) :
    ∃ t, Leg q s t 8 270 ∧ t.pc = 0x6f50 ∧ Hold o i s t ∧
      Points o i k t (left entry o i k) (right entry o i k) ∧
      t.getMem (half o i k+56) = 131 ∧ CacheOK q entry t ∧ Retained s t := by
  have cell (e : Fin 2) := quarter_cell r.ho r.hi e.isLt (live e).1
  obtain ⟨u,a,hold,mem,lft,rgt,ret,ready⟩ := halfSetup r hp
    (by rw [frozen.degree_eq]; exact hd) (cell 0) (cell 1) points
  rw [frozen.degree_eq] at ready
  obtain ⟨t,run,out⟩ := MenuChain.prefixRun q ready
  have h := after_call (half_cell r.ho r.hi r.hk) ready.ports out
  have loaded (e : Fin 2) :
      MenuChain.load u (quarter o i e (nonce entry k e)) = (quarterValue q entry o i e k).1 := by
    let key := Key.quarterKey ⟨o,r.ho⟩ ⟨i,r.hi⟩ e ⟨_,(live e).1⟩
    have keep := (Silent.same mem).keep
    exact ((cache key (live e).2).1.keep keep key.slot (live e).2).1
  let key := Key.halfKey ⟨o,r.ho⟩ ⟨i,r.hi⟩ ⟨k,r.hk⟩
  have eq : MenuChain.spec q u (header entry) (parent o i) (degree entry 0) 0 =
      key.value q entry := by
    unfold MenuChain.spec
    rw [lft,rgt,loaded 0,loaded 1]
    rfl
  rw [eq] at out
  have silent := Silent.same mem
  have link : key.linked entry s := ⟨points,live⟩
  have ku := Key.linked_keep link (congrFun mem _) silent.keep
  have zero : ¬ key.live u := fun nz => nz ((congrFun mem _).trans cold)
  obtain ⟨ok,_,keep⟩ := (silent.cache cache).fill zero ku out
  have pre := SignerLog.Scan.TargetStages.Issue.Menu.Front.halfCall.charge q a
    (by rw [hp]; decide) (by rw [hp]; decide)
  refine ⟨t,pre.trans (MenuChain.charge_run q ready run),out.pc.trans ret,hold.trans h,?_,out.flag,ok,silent.keep.trans keep⟩
  have l : t.getMem (links o i k) = s.getMem (links o i k) := out.links.trans (congrFun mem _)
  rw [Points,l]
  exact points
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open WordMem
open LogCap.OwnerWalk (Leg)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Retained half_slot quarter_slot)
variable {s entry : MachineState} {o i k : Nat} {q : Hash}

theorem fillPrice (r : Input o i k s) (hp : s.pc = 0x6e30)
    (key : s.getReg .x8 = w k) (hn : ∀ j < 2, nonce s k j < 5)
    (hd : ∀ j < 2, degree s j ≤ 7) (frozen : Frozen entry s) (cache : CacheOK q entry s)
    (cold : s.getMem (half o i k+56) = 0) :
    ∃ t, Leg q s t 24 855 ∧ Filled o i k s t ∧
      CacheOK q entry t ∧ Retained s t := by
  obtain ⟨a,ea,pa,ra,ga,ma,sil⟩ := prepareSilent hp r key
  have pre := SignerLog.Scan.TargetStages.Issue.Menu.Front.prepare.charge q ea
    (by rw [hp]; decide) (by rw [hp]; decide)
  have deg (j : Nat) (hj : j < 2) : degree entry j ≤ 7 := by
    rw [← frozen.degree_eq]
    exact hd j hj
  have small (j : Nat) (hj : j < 2) : nonce entry k j < 5 := by
    rw [← frozen.nonce_eq r.hk hj]
    exact hn j hj
  have fa := frozen.move ma.frame r.ho
  have head := ra.head
  rw [frozen.header_eq] at ra
  obtain ⟨b,eb,pb,hb,okb,kb,mb,cb,liveb⟩ :=
    quarterPrice ra pa (j := 0) (by decide) rfl (small _ (by decide)) (deg _ (by decide))
      fa (sil.cache cache) ((sil.flags _ (half_slot r.ho r.hi r.hk)).trans cold)
  have fb := fa.move hb.mem.frame r.ho
  obtain ⟨c,ec,pc',hc,okc,kc,mc,cc,livec⟩ :=
    quarterPrice (ra.keep hb) pb (j := 1) (by decide) rfl (small _ (by decide))
      (deg _ (by decide)) fb okb cb
  have p : Points o i k c (left entry o i k) (right entry o i k) := by
    rw [Points,mc,mb]
    exact ⟨(extractWord32_replaceWord32_other _ _).2.trans (extractWord32_replaceWord32_same _ _).1,
      (extractWord32_replaceWord32_same _ _).2⟩
  have live (e : Fin 2) : nonce entry k e < 5 ∧
      c.getMem (quarter o i e (nonce entry k e)+56) ≠ 0 := by
    refine ⟨small _ e.isLt,?_⟩
    obtain h0 | h1 : e.val = 0 ∨ e.val = 1 := by omega
    · rw [h0]
      have keep := kc _ (quarter_slot r.ho r.hi (show 0 < 2 by decide) (small _ (by decide)))
        liveb 56 (by decide)
      exact fun eq => liveb (keep.symm.trans eq)
    · rw [h1]
      exact livec
  have h := hb.trans hc
  obtain ⟨t,et,pt,ht,links,flag,okt,kt⟩ := halfPrice (ra.keep h) pc' (deg _ (by decide))
    (fb.move hc.mem.frame r.ho) okc cc p live
  have both := h.trans ht
  refine ⟨t,((pre.trans eb).trans ec).trans et,
    ⟨pt,?_,(ma.trans both.mem).frame,ma.trans both.mem,both.head.trans head,
      both.pad.trans ra.pad,?_,flag⟩,okt,((sil.keep.trans kb).trans kc).trans kt⟩
  · intro z hz
    exact (both.reg z (fun h => hz (List.mem_cons_of_mem _ h))).trans (ga z hz)
  · rw [left,right,frozen.nonce_eq r.hk (show 0 < 2 by decide),
      frozen.nonce_eq r.hk (show 1 < 2 by decide)]
    exact links
end

end Alias29.U2752.Signer.MenuMiss
