import SignLogA5QuarterInputs2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Signer.MenuMiss
open Issue (ownerStop)
variable {s t u : MachineState} {o i k j n : ℕ} {hdr : Word}

def flag (o i j n : ℕ) := quarter o i j n + 56
def branch (o i j n : ℕ) (s : MachineState) :=
  if s.getMem (flag o i j n) = 0 then pc (20+26*j) else pc (35+26*j)

structure Test (o i k j n : ℕ) (hdr : Word) (s t : MachineState) : Prop where
  next : t.pc = branch o i j n s
  state : Quarter o i k j n hdr t
  hold : Hold o i s t
  link : t.getMem (links o i k) = replaceWord32 (s.getMem (links o i k)) j
    ((quarter o i j n).truncate 32)
  away : ∀ z, z ≠ links o i k → t.getMem z = s.getMem z

theorem turn (q : Hash) (p : Place) (r : Live o i k hdr s)
    (hp : s.pc = pc (9+26*j)) (hj : j < 2) (key : nonce s k j = n) (hn : n < 5) :
    ∃ t, Chain.Listed p q s t 11 [] ∧ Test o i k j n hdr s t := by
  obtain ⟨a,ea,pa,key',ha,ma⟩ := Signer.MenuMiss.load hp r hj
  rw [key] at key'
  obtain ⟨eb,pb,pos,dst,key'',hb,mb⟩ := index pa (r.keep ha) hj key'
  have g := ha.trans hb
  have qtr : Quarter o i k j n hdr ((update j).toState a) :=
    ⟨r.keep g,pos,dst,key'',hj,hn⟩
  obtain ⟨t,ec,pt,rt,ht,mt⟩ := probe qtr pb
  have off (z : Word) (ne : z ≠ links o i k) :
      ((update j).toState a).getMem z = s.getMem z :=
    (indexFrame (r.keep ha) hj z ne).trans (congrFun ma z)
  have apart : quarter o i j n + 56 ≠ links o i k := by
    have sep : (quarter o i j n).toNat + 64 ≤ (links o i k).toNat := separate r.ho r.hi r.hk hj hn
    intro eq
    rw [← eq,BitVec.toNat_add,show (56 : Word).toNat = 56 by rfl] at sep
    omega
  rw [off _ apart] at pt
  have run := (ea.trans eb).trans ec
  refine ⟨t,quiet p q run ?_ ?_,pt,rt,g.trans ht,?_,fun z ne => (congrFun mt z).trans (off z ne)⟩
  · rw [hp]
    obtain rfl|rfl : j = 0 ∨ j = 1 := by omega
    all_goals decide +kernel
  · rw [pt]
    obtain rfl|rfl : j = 0 ∨ j = 1 := by omega
    all_goals split <;> decide
  · exact (congrFun mt _).trans (mb.trans (by rw [show a.getMem (links o i k) =
      s.getMem (links o i k) from congrFun ma _]))

structure Arm (o i k j n : ℕ) (hdr : Word) (s t : MachineState) : Prop where
  ready : Signer.MenuChain.Ready t hdr (serial o i j) (degree s 1) n (quarter o i j n)
  ret : t.getReg .x1 = pc (35+26*j)
  hold : Hold o i s t
  left : t.getReg .x6 = row o i j
  right : t.getReg .x7 = row o i j + w 32
  low : extractWord32 (t.getMem (quarter o i j n+48)) 0 = (w n).truncate 32
  away : ∀ z, z ≠ quarter o i j n+48 → t.getMem z = s.getMem z

theorem arm (q : Hash) (p : Place) (r : Quarter o i k j n hdr s)
    (hp : s.pc = pc (20+26*j)) (hd : degree s 1 ≤ 7) :
    ∃ t, Chain.Listed p q s t 15 [] ∧ Arm o i k j n hdr s t := by
  obtain ⟨b,eb,pb,rb,hb,_,low,off⟩ := save r hp
  have db : degree b 1 ≤ 7 := by rw [hb.mem.degree_eq]; exact hd
  obtain ⟨t,ec,ready,ret,hc,mc,left,right⟩ := launchQuarter rb pb db
  rw [hb.mem.degree_eq] at ready
  refine ⟨t,quiet p q (eb.trans ec) ?_ ?_,ready,ret,hb.trans hc,left,right,
    (congrArg (fun z => extractWord32 z 0) (congrFun mc _)).trans low,
    fun z ne => (congrFun mc z).trans (off z ne)⟩
  · rw [hp]
    obtain rfl|rfl : j = 0 ∨ j = 1 := by have := r.hj; omega
    all_goals decide +kernel
  · rw [ready.pc]; decide

theorem Arm.dryLink (a : Arm o i k j n hdr s t) (hj : j < 2) : Chain.Link t := by
  rw [Chain.Link,a.ret]
  obtain rfl|rfl : j = 0 ∨ j = 1 := by omega
  all_goals decide

theorem Arm.finish (a : Arm o i k j n hdr s t) (r : Quarter o i k j n hdr s)
    {pair : Signer.MenuChain.Triple × Signer.MenuChain.Triple}
    (out : Signer.MenuChain.Done t u hdr (quarter o i j n) pair) :
    u.pc = pc (35+26*j) ∧ Hold o i s u ∧ u.getMem (links o i k) = s.getMem (links o i k) := by
  have sep : (quarter o i j n).toNat + 64 ≤ (links o i k).toNat := separate r.ho r.hi r.hk r.hj r.hn
  have lo := r.cell.span.2
  refine ⟨out.pc.trans a.ret,a.hold.trans (after_call r.cell a.ready.ports out),
    (out.frame _ (.inr (by omega)) (.inr sep)).trans (a.away _ ?_)⟩
  intro e
  rw [e,BitVec.toNat_add,show (48 : Word).toNat = 48 by rfl] at sep
  omega
end

section
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss
open Issue (ownerStop)
open Cache (Slot Paired Meta addrOf quarterSlot quarterAddr)
variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word}
  {o : Fin h.count} {i j : Fin 2} {k : Fin 25} {n : Fin 5}

theorem heldData (data : MenuData h s t) {a b : ℕ}
    (ho : a < 64) (l : Hold a b s u) (r : Hold a b t v) : MenuData h u v :=
  data.move (copy l.mem ho) (copy r.mem ho)

private theorem meta (l : Arm o.val i.val k.val j.val n.val hdr s u)
    (r : Arm o.val i.val k.val j.val n.val hdr t v) :
    Meta L (quarterSlot o i j n) (u.getMem (addrOf (quarterSlot o i j n)+48))
      (v.getMem (addrOf (quarterSlot o i j n)+48)) := by
  have lt : (quarterSlot o i j n).2.val < 20 := by simp only [quarterSlot]; omega
  constructor
  · intro _
    rw [quarterAddr,l.low,r.low]
    refine ⟨rfl,?_⟩
    rw [w,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  · intro ge
    omega

private theorem fill (q : Hash) {p : Place} (tag : Chain.Header p hdr)
    (data : MenuData h s t) (cache : Paired L s t) (cold : quarterSlot o i j n ∉ L)
    (left : Quarter o.val i.val k.val j.val n.val hdr s)
    (right : Quarter o.val i.val k.val j.val n.val hdr t)
    (l : Arm o.val i.val k.val j.val n.val hdr s u)
    (r : Arm o.val i.val k.val j.val n.val hdr t v) :
    ∃ a b, good q ownerStop (.leaf p) u a 243 ∧ good q ownerStop (.leaf p) v b 243 ∧
      Paired (insert (quarterSlot o i j n) L) a b ∧
      a.pc = pc (35+26*j.val) ∧ b.pc = pc (35+26*j.val) ∧
      Hold o.val i.val s a ∧ Hold o.val i.val t b ∧
      a.getMem (links o.val i.val k.val) = s.getMem (links o.val i.val k.val) ∧
      b.getMem (links o.val i.val k.val) = t.getMem (links o.val i.val k.val) := by
  have stage := cache.move
    (Cache.Keep.coldStore (t := u) cold (by rw [quarterAddr]; exact l.away))
    (Cache.Keep.coldStore (t := v) cold (by rw [quarterAddr]; exact r.away))
  have same := heldData data left.ho l.hold r.hold
  obtain ⟨xl,xr⟩ := same.loads o.isLt i.isLt j.isLt
  have eq := Chain.sameRoot (s := u) (t := v) q hdr (serial o.val i.val j.val) (degree s 1) (degree t 1) n.val
    (by rw [l.left,r.left]; exact xl) (by rw [l.right,r.right]; exact xr)
  obtain ⟨a,pathA,outA⟩ := Chain.run q l.ready tag (l.dryLink j.isLt)
  obtain ⟨b,pathB,outB⟩ := Chain.run q r.ready tag (r.dryLink j.isLt)
  obtain ⟨pa,ha,ma⟩ := l.finish left outA
  obtain ⟨pb,hb,mb⟩ := r.finish right outB
  rw [← quarterAddr o i j n] at outA outB
  have cert := stage.fillAcross cold outA outB eq (Cache.smallSpec _ _ _ _ _ _)
      (Cache.smallSpec _ _ _ _ _ _) (meta l r)
  exact ⟨a,b,pathA,pathB,cert.1,pa,pb,ha,hb,ma,mb⟩

theorem coldRun (q : Hash) {p : Place} (tag : Chain.Header p hdr)
    (data : MenuData h s t) (cache : Paired L s t) (cold : quarterSlot o i j n ∉ L)
    (left : Quarter o.val i.val k.val j.val n.val hdr s)
    (right : Quarter o.val i.val k.val j.val n.val hdr t)
    (lp : s.pc = pc (20+26*j.val)) (rp : t.pc = pc (20+26*j.val)) (hd : degree s 1 ≤ 7) :
    ∃ a b, good q ownerStop (.leaf p) s a 258 ∧ good q ownerStop (.leaf p) t b 258 ∧
      Paired (insert (quarterSlot o i j n) L) a b ∧
      a.pc = pc (35+26*j.val) ∧ b.pc = pc (35+26*j.val) ∧
      Hold o.val i.val s a ∧ Hold o.val i.val t b ∧
      a.getMem (links o.val i.val k.val) = s.getMem (links o.val i.val k.val) ∧
      b.getMem (links o.val i.val k.val) = t.getMem (links o.val i.val k.val) := by
  obtain ⟨u,pre,l⟩ := arm q p left lp hd
  obtain ⟨v,pre',r⟩ := arm q p right rp (data.degrees 1 (by decide))
  obtain ⟨a,b,post,post',rest⟩ := fill q tag data cache cold left right l r
  exact ⟨a,b,goodTrans _ _ _ _ _ _ _ _ pre.goodPath post,goodTrans _ _ _ _ _ _ _ _ pre'.goodPath post',rest⟩
end

#print axioms coldRun
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath
