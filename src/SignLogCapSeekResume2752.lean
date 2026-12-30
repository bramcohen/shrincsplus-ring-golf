import SignLogCapSeekMoves2752

/-! resume_move of docs/reduction/SignLogSeekInvariant2752.md: a resumed callback returns
to the seek in the second root phase with the same consumed pointer. Done.frame gives
Keep and the root STEP / CUR doubleword, Done.snapshot the root registers, Resume the
ports and control word, and every non-resume exit lands at l.link, which differs from
l.seek. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan
open Signer.Scan.Stores.OwnerOffer (Tree regs count query Snapshot)
open Signer.Scan.Stores.OwnerOffer.Callback
set_option autoImplicit false

variable {s t : M}

theorem away_nat {q : Word} (o : q.toNat < 0x100010 ∨ 0x100070 ≤ q.toNat)
    (a : q.toNat < 0x4000 ∨ 0x4060 ≤ q.toNat) (b : q.toNat < 0x42000 ∨ 0x420a8 ≤ q.toNat)
    (c : q.toNat ≠ 0x18f8) (d : q.toNat ≠ 0x2008) : Away q ∧ q ≠ 0x2008 :=
  ⟨⟨o,a,b,fun e => c (by rw [e]; rfl)⟩,fun e => d (by rw [e]; rfl)⟩

theorem away_fixed {q : Word} (hq : fixedAddr q) : Away q ∧ q ≠ 0x2008 := by
  unfold fixedAddr at hq
  exact away_nat (by omega) (by omega) (by omega) (by omega) (by omega)

theorem away_high {q : Word} (hq : 0x101000 ≤ q.toNat) : Away q ∧ q ≠ 0x2008 :=
  away_nat (by omega) (by omega) (by omega) (by omega) (by omega)

theorem away_window {q : Word} (lo : 0x44000 ≤ q.toNat) (hi : q.toNat < 0x48000) :
    Away q ∧ q ≠ 0x2008 :=
  away_nat (by omega) (by omega) (by omega) (by omega) (by omega)

variable {l : Tree} {a : BitVec 256}

theorem done_mem (d : Done l s t a) {q : Word} (aw : Away q ∧ q ≠ 0x2008) :
    t.getMem q = s.getMem q :=
  d.frame q aw.1 aw.2

/-- Done gives Keep. -/
theorem done_keep (d : Done l s t a) : Keep s t := by
  have x26 : t.getReg .x26 = s.getReg .x26 := congrArg Snapshot.twins d.snapshot
  exact ⟨fun q hq => done_mem d (away_fixed hq),
    fun q hq _ => done_mem d (away_high hq),
    fun q lo hi => done_mem d (away_window lo hi),
    done_mem d (away_nat (by decide) (by decide) (by decide) (by decide) (by decide)),x26⟩

theorem done_root (d : Done l s t a) (c : ℕ) (hc : 24 ≤ c) (hc' : c < 32) :
    rd t (fr 1 + BitVec.ofNat 64 c) = rd s (fr 1 + BitVec.ofNat 64 c) := by
  apply rd_congr
  have e := frame_align 1 c (by decide) (by omega)
  apply done_mem d
  apply away_nat <;> rw [e] <;> omega

theorem choices_keep (fix : Fixed s t) (c : Choices s) : Choices t := by
  intro j dd
  have hb : ∀ e : ℕ, e ≤ 16 →
      fixedAddr (OwnerFinish.bank j dd + BitVec.ofNat 64 e) := by
    intro e he
    unfold fixedAddr OwnerFinish.bank Reveal.atN
    right; right; right
    have := j.isLt
    have := dd.isLt
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 0x800000 + 24*(54*j.val+dd.val) < 2^64),
      Nat.mod_eq_of_lt (by omega : e < 2^64),Nat.mod_eq_of_lt (by omega)]
    omega
  have e0 : t.getMem (OwnerFinish.bank j dd) = s.getMem (OwnerFinish.bank j dd) := by
    have := fix _ (hb 0 (by decide))
    simpa only [show BitVec.ofNat 64 0 = (0 : Word) from rfl,add_zero] using this
  have e8 : t.getMem (OwnerFinish.bank j dd + 8) = s.getMem (OwnerFinish.bank j dd + 8) :=
    fix _ (hb 8 (by decide))
  have e16 : t.getMem (OwnerFinish.bank j dd + 16) = s.getMem (OwnerFinish.bank j dd + 16) :=
    fix _ (hb 16 (by decide))
  have same : Reveal.lowerValue t (OwnerFinish.bank j dd) =
      Reveal.lowerValue s (OwnerFinish.bank j dd) := by
    unfold Reveal.lowerValue
    rw [e0,e8,e16]
  rw [same]
  exact c j dd

private theorem link_ne_seek (l : Tree) : l.link ≠ l.seek := by
  cases l <;> decide

theorem resume_move_holds (W : M → Prop) (l : Tree) (p : Place) (h : Hash) (u s t : M) :
    resume_move W l p h u s t := by
  rintro ⟨_,_,n,k,q,⟨ps,inst,ch,su,ca,tr,tw,x4,x6,x7,x3,lk,cnt,tab,stp⟩,bk,⟨klt,mem,cur⟩,_⟩
    d r wt
  have kp := done_keep d
  have sn := d.snapshot
  simp only [regs,Snapshot.mk.injEq] at sn
  obtain ⟨s4,s6,s7,_,_,_,s27,_⟩ := sn
  have pass : (regs s).pass = 0 := x7
  have pc : t.pc = l.seek := by rw [r.pc,if_pos pass]
  have count_t : count t ≠ 0 := by
    cases d.exit with
    | stop _ e => exact absurd (e.1.symm.trans pc) (link_ne_seek l)
    | last _ _ e => exact absurd (e.1.symm.trans pc) (link_ne_seek l)
    | resume _ more _ => rw [d.debit]; exact more
    | veto _ _ e => exact absurd (e.1.symm.trans pc) (link_ne_seek l)
    | select _ _ e _ => exact absurd (e.1.symm.trans pc) (link_ne_seek l)
  have pool := inst.1
  -- the supplier and peer slots are within capacity
  have sz := bk.1
  have node2 : node l 2 := ⟨le_rfl,by cases l <;> decide⟩
  have node3 : node l 3 := ⟨by decide,by cases l <;> decide⟩
  have c2 := (su 2 node2).1
  have c3 := (su 3 node3).1
  obtain ⟨n2,n3⟩ := sz
  have sup_node : node l (2+k%2) := by
    rcases Nat.mod_two_eq_zero_or_one k with e|e <;> rw [e]
    · exact node2
    · exact node3
  have sup_cap : k/2 < cap l (2+k%2) := by
    rcases Nat.mod_two_eq_zero_or_one k with e|e <;> rw [e] <;> omega
  have peer_node : node l (3-k%2) := by
    rcases Nat.mod_two_eq_zero_or_one k with e|e <;> rw [e]
    · exact node3
    · exact node2
  have peer_cap : n (3-k%2) ≤ cap l (3-k%2) := (su _ peer_node).1
  have sup_rd : rd t (supplier l k + 24) = rd s (supplier l k + 24) :=
    rd_slot kp.slot.slots l sup_node.2 sup_cap (by decide)
  have peers_t : peers l n k t = peers l n k s := by
    unfold peers
    rw [sup_rd,chainAt_keep kp.slot peer_node.2 peer_cap]
  have cur_t : rd t (fr 1+28) = rd s (fr 1+28) := done_root d 28 (by decide) (by decide)
  have stp_t : rd t (fr 1+24) = rd s (fr 1+24) := done_root d 24 (by decide) (by decide)
  refine ⟨wt,pc,n,k,⟨?_,installed_move_holds l u s t inst kp,choices_keep kp.1 ch,
    suspended_move_holds l n s t su kp,cache_move_inst l h u s t inst ca kp,
    trees_move_inst l h u n s t inst pool su tr kp,twins_move_holds l n s t su tw kp,
    s4.trans x4,s6.trans x6,s7.trans x7,r.ctrl,(done_mem d (away_nat (by decide) (by decide)
      (by decide) (by decide) (by decide))).trans lk,count_t,d.table tab,stp_t.trans stp⟩,
    .inr ⟨banks_move_susp l p n (k+1) s t su pool bk kp,q,klt,peers_t ▸ mem,cur_t.trans cur⟩⟩
  exact ports_move_holds s t ps kp (d.base.trans ps.1.symm) s27 r.hash r.src r.len r.dst r.pos

#print axioms done_keep
#print axioms choices_keep
#print axioms resume_move_holds
end Alias29.U2752.LogHeads.Bucket.Site.S11
