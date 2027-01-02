import SignLogA5QuarterFill2752

/-! The entire paired quarter at either side and nonce. See SignLogA5Quarter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.WordMem
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Hot addrOf halfSlot quarterSlot halfAddr quarterAddr credit)
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2800000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word}
  {o : Fin h.count} {i j : Fin 2} {k : Fin 25} {n : Fin 5}

structure Returned (o i k j n : ℕ) (s t : MachineState) : Prop where
  next : t.pc = pc (35+26*j)
  hold : Hold o i s t
  link : t.getMem (links o i k) = replaceWord32 (s.getMem (links o i k)) j
    ((quarter o i j n).truncate 32)

private theorem hot (mem : quarterSlot o i j n ∈ L)
    (flags : ∀ z, Hot s z ↔ z ∈ L) (r : Test o.val i.val k.val j.val n.val hdr s u) :
    Returned o.val i.val k.val j.val n.val s u := by
  have ne := (flags _).mpr mem
  rw [Hot,quarterAddr] at ne
  exact ⟨by rw [r.next,branch,flag,if_neg ne],r.hold,r.link⟩

private theorem miss (cold : quarterSlot o i j n ∉ L)
    (flags : ∀ z, Hot s z ↔ z ∈ L) (r : Test o.val i.val k.val j.val n.val hdr s u) :
    u.pc = pc (20+26*j.val) := by
  have zero := mt (flags _).mp cold
  rw [Hot,quarterAddr,ne_eq,not_not] at zero
  rw [r.next,branch,flag,if_pos zero]

theorem pairedBlocks (q : Hash) {p : Place} (tag : Chain.Header p hdr)
    (data : MenuData h s t) (cache : Paired L s t) (cold : halfSlot o i k ∉ L)
    (left : Live o.val i.val k.val hdr s) (right : Live o.val i.val k.val hdr t)
    (lp : s.pc = pc (9+26*j.val)) (rp : t.pc = pc (9+26*j.val))
    (key : nonce s k.val j.val = n.val) (hd : degree s 1 ≤ 7) :
    ∃ a b len M blocks,
      GoodBlocks q ownerStop (.leaf p) s a len blocks ∧ GoodBlocks q ownerStop (.leaf p) t b len blocks ∧
      Cache.blockCredit M + blocks = Cache.blockCredit L ∧
      Paired M a b ∧ L ⊆ M ∧ quarterSlot o i j n ∈ M ∧ halfSlot o i k ∉ M ∧
      len + credit M ≤ 26 + credit L ∧
      Returned o.val i.val k.val j.val n.val s a ∧ Returned o.val i.val k.val j.val n.val t b := by
  have key' := (commonNonce data.high k.isLt j.isLt).trans key
  obtain ⟨u,pre,l⟩ := turn q p left lp j.isLt key n.isLt
  obtain ⟨v,pre',r⟩ := turn q p right rp j.isLt key' n.isLt
  have stage := cache.move
    (Cache.Keep.coldStore (t := u) cold (by rw [halfAddr]; exact l.away))
    (Cache.Keep.coldStore (t := v) cold (by rw [halfAddr]; exact r.away))
  by_cases live : quarterSlot o i j n ∈ L
  · exact ⟨u,v,11,L,0,pre,pre',Nat.add_zero _,stage,fun _ hx => hx,live,cold,by omega,
      hot live cache.left l,hot live cache.right r⟩
  have after := heldData data left.ho l.hold r.hold
  obtain ⟨a,b,post,post',cert,pa,pb,ha,hb,ma,mb⟩ :=
    coldRun q tag after stage live l.state r.state (miss live cache.left l)
      (miss live cache.right r) (by rw [l.hold.mem.degree_eq]; exact hd)
  have diff : halfSlot o i k ≠ quarterSlot o i j n := by
    intro eq
    have why := congrArg (fun z : Slot h => z.2.val) eq
    simp only [halfSlot,quarterSlot] at why
    omega
  have use := Cache.consume live
  refine ⟨a,b,269,insert (quarterSlot o i j n) L,8,pre.trans post,
    pre'.trans post',Cache.blockCredit_consume live,cert,fun _ hx => Finset.mem_insert.mpr (.inr hx),
    Finset.mem_insert_self _ _,?_,by omega,⟨pa,l.hold.trans ha,ma.trans l.link⟩,
    ⟨pb,r.hold.trans hb,mb.trans r.link⟩⟩
  simp only [Finset.mem_insert,diff,cold,or_self,not_false_eq_true]

theorem paired (q : Hash) {p : Place} (tag : Chain.Header p hdr)
    (data : MenuData h s t) (cache : Paired L s t) (cold : halfSlot o i k ∉ L)
    (left : Live o.val i.val k.val hdr s) (right : Live o.val i.val k.val hdr t)
    (lp : s.pc = pc (9+26*j.val)) (rp : t.pc = pc (9+26*j.val))
    (key : nonce s k.val j.val = n.val) (hd : degree s 1 ≤ 7) :
    ∃ a b len M, good q ownerStop (.leaf p) s a len ∧ good q ownerStop (.leaf p) t b len ∧
      Paired M a b ∧ L ⊆ M ∧ quarterSlot o i j n ∈ M ∧ halfSlot o i k ∉ M ∧
      len + credit M ≤ 26 + credit L ∧
      Returned o.val i.val k.val j.val n.val s a ∧ Returned o.val i.val k.val j.val n.val t b := by
  obtain ⟨a,b,len,M,_,path,other,_,rest⟩ :=
    pairedBlocks q tag data cache cold left right lp rp key hd
  exact ⟨a,b,len,M,path.good,other.good,rest⟩

#print axioms paired
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath
