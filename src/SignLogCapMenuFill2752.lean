import SignLogCapMenuHalf2752
import SignLogCapMenuIndex2752

/-! See docs/reduction/SignLogCapChildMenu2752.md, "Cache and packet".
Keep both quarter certificates across the two link stores. -/
namespace Alias29.U2752.Signer.MenuMiss
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open WordMem
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Retained half_slot quarter_slot)
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 1800000

variable {s entry : MachineState} {o i k : Nat} {q : Hash}

theorem fillPrefix (r : Input o i k s) (hp : s.pc = 0x6e30)
    (key : s.getReg .x8 = w k) (hn : ∀ j < 2, nonce s k j < 5)
    (hd : ∀ j < 2, degree s j ≤ 7) (frozen : Frozen entry s) (act : o < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s)
    (cold : s.getMem (half o i k+56) = 0) :
    ∃ t b, b ≤ 801 ∧ Prefix SignerLog.image q ownerStop s t b ∧ Filled o i k s t ∧
      CacheOK q entry t ∧ Retained s t := by
  obtain ⟨a,ea,pa,ra,ga,ma,sil⟩ := prepareSilent hp r key
  have pre := SignerLog.Scan.TargetStages.Issue.Menu.Front.prepare.run q ea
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
  obtain ⟨b,l,bl,eb,pb,hb,okb,kb,mb,cb,liveb⟩ :=
    quarterPrefix ra pa (j := 0) (by decide) rfl (small _ (by decide)) (deg _ (by decide))
      fa (sil.cache cache) ((sil.flags _ (half_slot r.ho r.hi r.hk)).trans cold)
  have fb := fa.move hb.mem.frame r.ho
  obtain ⟨c,m,cm,ec,pc',hc,okc,kc,mc,cc,livec⟩ :=
    quarterPrefix (ra.keep hb) pb (j := 1) (by decide) rfl (small _ (by decide))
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
  obtain ⟨t,et,pt,ht,links,flag,okt,kt⟩ := halfPrefix (ra.keep h) pc' (deg _ (by decide))
    (fb.move hc.mem.frame r.ho) act okc cc p live
  have both := h.trans ht
  refine ⟨t,9+l+m+254,by omega,((pre.trans eb).trans ec).trans et,
    ⟨pt,?_,(ma.trans both.mem).frame,ma.trans both.mem,both.head.trans head,
      both.pad.trans ra.pad,?_,flag⟩,okt,((sil.keep.trans kb).trans kc).trans kt⟩
  · intro z hz
    exact (both.reg z (fun h => hz (List.mem_cons_of_mem _ h))).trans (ga z hz)
  · rw [left,right,frozen.nonce_eq r.hk (show 0 < 2 by decide),
      frozen.nonce_eq r.hk (show 1 < 2 by decide)]
    exact links

end Alias29.U2752.Signer.MenuMiss
