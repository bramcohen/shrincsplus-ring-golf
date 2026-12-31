import SignLogCapMenuResolve2752

/-! See docs/reduction/SignLogCapChildMenu2752.md, "Cache and packet". -/
namespace Alias29.U2752.Signer.MenuMiss
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.TargetStages.Issue.Menu.Front (first second)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Silent Retained half_slot)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1300000

variable {s t entry : MachineState} {o i k j n : Nat} {q : Hash} {hdr : Word}

theorem indexOther (r : Live o i k hdr s) (hj : j < 2)
    (z : Word) (hz : z ≠ half o i k + 48) :
    ((update j).toState s).getMem z = s.getMem z := by
  have out : z ≠ s.getReg .x31 + w 48 := by rw [r.ptr]; exact hz
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals
    change (if z = s.getReg .x31 + w 48 then _ else s.getMem z) = s.getMem z
    rw [if_neg out]

private theorem indexPrefix (q : Hash) (hj : j < 2) (hp : s.pc = pc (9+26*j))
    (run : Steps image s 9 12 t) : Prefix SignerLog.image q ownerStop s t 9 := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact first.run q run (by rw [hp]; decide) (by rw [hp]; decide)
  · exact second.run q run (by rw [hp]; decide) (by rw [hp]; decide)

theorem quarterPrefix (r : Live o i k (header entry) s) (hp : s.pc = pc (9+26*j))
    (hj : j < 2) (key : nonce entry k j = n) (hn : n < 5) (hd : degree entry 1 ≤ 7)
    (frozen : Frozen entry s) (cache : CacheOK q entry s) (cold : s.getMem (half o i k+56) = 0) :
    ∃ t b, b ≤ 269 ∧ Prefix SignerLog.image q ownerStop s t b ∧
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
  obtain ⟨t,b,c,seg,pt,ht,ok,keep,out,flag,live⟩ :=
    resolvePrefix qtr pb hd (frozen.move g.mem.frame r.ho) (silent.cache cache)
  refine ⟨t,9+b,by omega,(indexPrefix q hj hp (ea.trans eb)).trans seg,pt,g.trans ht,ok,
    silent.keep.trans keep,out.trans (mb.trans ?_),flag.trans ((silent.flags _ slot).trans cold),live⟩
  rw [MachineState.getMem,ma]
  rfl

end Alias29.U2752.Signer.MenuMiss
