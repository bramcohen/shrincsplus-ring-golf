import SignLogCapWalkEdgeRoot2752
import SignLogCapWalkPay2752
import SignLogCapWalkDescent2752
import SignLogCapMenuRekey2752

/-! The offer cut of the owner walk (CERT.8.2.4.6 of docs/reduction/Carbon3OwnerWalkLive.md):
empty debit exit, selected exit, and paid-offer resumption back to `rootPending` with
rebased menu entry.

Hypotheses: none beyond the live predicate of the cut being left. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout remaining)
open Signer.Scan.Stores.OwnerOffer (Pair count regs query Children Outside Snapshot)
open Signer.Scan.Stores.OwnerOffer.Callback (Veto Away)
open Signer.Scan.Attached.Route (height)
open SignerLog.Scan.TargetStages.Issue.Opening (SelectedReturn)
open LogHeads.Bucket.Site (ChildReady Fixed fixedAddr head)
open LogHeads.Bucket.Site.ChildInsert (MenuSame rebase frameSilent frozen_iff)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Returned)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {z tree t₀ u : MachineState} {q : Hash} {mark : Mark} {fs : History Place}
  {i j : Nat} {p : Place} {a : Account} {step : Nat} {xs : List Word} {e : Word}

/-- At an offer with no count left, the walk leaves through the empty debit. -/
theorem edge_offer_empty {b : Budget}
    (ret : Retained z tree q mark fs i j p t₀ u)
    (offer : OfferRegs t₀ u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .atOffer) b)
    (empty : count u = 0) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  obtain ⟨_, pc, _⟩ := cut
  have four : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  refine empty_edge ret.retry (ownerTree_link p) offer.stack offer.ctrl ret.link pc empty ?_
  have w := ok.2.2.2
  simp only [phi, reserve] at w
  omega

/-- A selected reply of the callback at an offer is a typed return. -/
theorem offer_selected {v : BitVec 256} {t : MachineState}
    (phys : Physical (height p) q t₀ a u) (ret : Retained z tree q mark fs i j p t₀ u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e))
    (done : Signer.Scan.Stores.OwnerOffer.Callback.Done (ownerTree p) u t v)
    (back : Signer.Scan.Stores.OwnerOffer.Callback.Back (ownerTree p) t 1) : SelectedReturn t := by
  obtain ⟨_, _, _, _, _, left, right⟩ := cut
  obtain ⟨n, row⟩ := ret.row
  exact Stored.selected (Slots.stored (k := Signer.Scan.PathWire.profile p) phys.store.slots
      left right) ret.header row ret.path (Slots.menu phys.store.slots phys.cache) done back

/-- The pair at an offer is a pair of entries. -/
theorem offer_pair (phys : Physical (height p) q t₀ a u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e)) :
    Pair (regs u) := by
  obtain ⟨_, _, _, _, _, left, right⟩ := cut
  exact ⟨phys.store.slots.valid _ _ left, phys.store.slots.valid _ _ right⟩

/-- The offer credit is inside the ordinary budget. -/
theorem offer_room {b : Budget} (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .atOffer) b) : credit u ≤ b.ordinary := by
  have w := ok.2.2.2
  simp only [phi, reserve, usage, credit] at w ⊢
  omega

private theorem lift_edge {h : Hash} {done : MachineState → Prop} {L L' : Live}
    {b : Budget} {s : MachineState} (inc : ∀ b u, L b u → L' b u)
    (e : Edge h done L b s) : Edge h done L' b s := by
  cases e with
  | finish out => exact .finish out
  | step tag n next pay pos run =>
    refine .step tag n next pay pos ?_
    exact run.bind (b' := 0) (o' := 0) fun v hv => .next (hv.imp_right (inc next v))

private theorem menuTable_rebase {t : MachineState} (tab : Signer.Scan.Stores.Menu.Table t₀) :
    Signer.Scan.Stores.Menu.Table (rebase t₀ t) := by
  have byteEq (j : Nat) (hj : j < 1233) :
      (rebase t₀ t).getByte (Signer.MenuMiss.w (0xffb400 + j)) =
      t₀.getByte (Signer.MenuMiss.w (0xffb400 + j)) := by
    rw [MachineState.getByte, MachineState.getByte, (MenuSame.patch t₀ t).high]
    simp only [alignToDword_toNat, Signer.MenuMiss.w, BitVec.toNat_ofNat]
    omega
  exact ⟨fun j hj => by rw [byteEq j hj]; exact tab.1 j hj,
    fun j hj => by rw [byteEq j (by omega)]; exact tab.2 j hj⟩

private theorem pointer_eq_of_high {s t : MachineState}
    (high : ∀ x : Word, 0x100070 ≤ x.toNat → t.getMem x = s.getMem x)
    {w : Word} (hw : 0x100078 ≤ w.toNat) :
    LogHeads.Append.pointer t w = LogHeads.Append.pointer s w := by
  simp only [LogHeads.Append.pointer, WordMem.getWord32_eq]
  rw [high (alignToDword w) (by rw [alignToDword_toNat]; omega)]

/-- Complete offer edge of the owner walk (CERT.8.2.4.6): handles empty debit,
selected/stopped/vetoed exits, and paid-offer resumption back to `rootPending`
with a rebased menu entry. -/
theorem edge_offer {b : Budget}
    (tab : Signer.Scan.Stores.Menu.Table t₀)
    (degree : ∀ k < 2, Signer.MenuMiss.degree t₀ k ≤ 7)
    (phys : Physical (height p) q t₀ a u)
    (ret : Retained z tree q mark fs i j p t₀ u)
    (offer : OfferRegs t₀ u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.atOffer step xs e))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .atOffer) b) :
    Edge q (Returned z tree q mark fs i j p)
      (fun b u => ∃ entry : MachineState, Signer.Scan.Stores.Menu.Table entry ∧
        (∀ k < 2, Signer.MenuMiss.degree entry k ≤ 7) ∧
        LiveAt z tree q mark fs i j p entry b u) b u := by
  by_cases empty : count u = 0
  · exact lift_edge (fun _ _ h => ⟨t₀, tab, degree, h⟩) (edge_offer_empty ret offer cut ok empty)
  obtain ⟨rows, pc, st, len, held, _, _⟩ := cut
  obtain ⟨bal, room⟩ := offer_premises ok rfl rfl
  refine paid_edge (l := ownerTree p) ret.retry (ownerTree_link p) pc offer.ctrl offer.stack
    ret.link empty ret.padLt (offer_pair phys cut) ret.offers bal room
    (fun _ done _ back _ => offer_selected phys ret cut done back) ?_
  intro t done go retry' padLt' cntNext costEq
  have high (x : Word) (lo : 0x100070 ≤ x.toNat) : t.getMem x = u.getMem x :=
    done.frame x ⟨Or.inr lo, Or.inr (by omega), Or.inr (by omega),
      by rintro rfl; exact absurd lo (by decide)⟩ (by rintro rfl; exact absurd lo (by decide))
  have fixed : Fixed u t := by
    intro x hx
    unfold fixedAddr at hx
    exact done.frame x ⟨by unfold Outside; omega, by omega, by omega,
      by rintro rfl; exact absurd hx (by decide)⟩ (by rintro rfl; exact absurd hx (by decide))
  have ms : MenuSame u t := by
    intro x ne hx
    exact done.frame x ⟨by unfold Outside; omega, by omega, by omega, ne⟩
      (by rintro rfl; exact absurd hx (by decide))
  let entry' := rebase t₀ t
  have patch : MenuSame t₀ entry' := MenuSame.patch t₀ t
  have tx4 : t.getReg .x4 = 0x101040 := (congrArg Snapshot.node done.snapshot).trans offer.node
  have tx6 : t.getReg .x6 = 0x101040 := (congrArg Snapshot.root done.snapshot).trans offer.root
  have tx7 : t.getReg .x7 = 0 := (congrArg Snapshot.pass done.snapshot).trans offer.mode
  have tx27 : t.getReg .x27 = 131 := (congrArg Snapshot.radix done.snapshot).trans offer.radix
  have h1 : 1 < 2 * (height p).count := by cases height p <;> decide
  have upd : Heap.Update u t 1 0 := by
    refine ⟨by decide, ?_, ?_, fun x lo _ _ _ => high x (by omega)⟩
    · rw [TopSeek.first, TopSeek.first, high (framePtr 1) (by decide)]
    · rw [Heap.endAt, Heap.endAt, TopSeek.word, TopSeek.word,
        show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl, BitVec.add_zero,
        high (framePtr 1) (by decide), Nat.mul_zero, Nat.add_zero]
  have inv' : Heap.Inventory (height p) t a.c := by
    have eq : Heap.bump a.c 1 0 = a.c := by funext r; simp [Heap.bump]
    rw [← eq]
    exact phys.store.placed.toInventory.move upd
      (by simpa using (phys.store.placed.cells 1 le_rfl h1).size)
  have pool := fixed.framePool ((childLayout (height p)).used_pool a.c)
  have store' : Store (height p) t a.c :=
    ⟨phys.store.placed.move inv' upd,
      phys.store.fields.move (by decide : 1 < 128) (fun z lo _ _ _ => high z (by omega)),
      phys.store.slots.move (frameSilent pool).keep (fun _ x hx => pool.pair x hx.used)⟩
  have moveHeads {r : Nat} (lo : 2 ≤ r) (hi : r ≤ 3) (cap : (childLayout (height p)).cap r = 12250)
      (hd : ∃ ps ends, Heads u (head ((childLayout (height p)).limit r))
        (RowUsed (height p) a.c r) ps ends) :
      ∃ ps ends, Heads t (head ((childLayout (height p)).limit r))
        (RowUsed (height p) a.c r) ps ends := by
    obtain ⟨ps, ends, hds⟩ := hd
    refine ⟨ps, ends, hds.move (fun k => pointer_eq_of_high high ?_)
      (fun x hx => pointer_eq_of_high high ?_)⟩
    · have rm := (childLayout (height p)).limit_room lo cap
      have hn := (childLayout (height p)).head_nat lo cap k
      omega
    · have p28 := plus28 lo hi hx
      omega
  have phys' : Physical (height p) q entry' a t :=
    ⟨phys.valid, store',
      moveHeads le_rfl (by decide) (root_caps (height p)).1 phys.heads2,
      moveHeads (by decide) le_rfl (root_caps (height p)).2 phys.heads3,
      patch.transport ((frameSilent pool).cache phys.cache),
      (frozen_iff phys.frozen).mp ms⟩
  have t4320 : t.getMem 4320 = t₀.getMem 4320 :=
    (done.frame 4320 (by unfold Away Outside; decide) (by decide)).trans ret.pos
  have ret' : Retained z tree q mark fs i j p entry' t :=
    ⟨retry',
      (done.frame 0x100000 (by unfold Away Outside; decide) (by decide)).trans ret.link,
      ret.header.callback done,
      by obtain ⟨n, hn⟩ := ret.row
         exact ⟨n, (done.frame 4368 (by unfold Away Outside; decide) (by decide)).trans hn⟩,
      (done.frame 0x1908 (by unfold Away Outside; decide) (by decide)).trans ret.path,
      done.table ret.offers,
      t4320.trans (MachineState.getMem_setMem_ne (by decide)).symm,
      padLt'⟩
  have tctrl : t.getMem 0x100008 = t.getMem 4320 :=
    (done.frame 0x100008 (by unfold Away Outside; decide) (by decide)).trans
      (offer.posSave.trans t4320.symm)
  have tpkt : t.getMem 0x2008 = t.getMem 4320 :=
    go.pos.trans (offer.posSave.trans t4320.symm)
  have regs' : TreeRegs t :=
    ⟨⟨done.base, tx27, go.hash, go.src, go.len, go.dst, tpkt, tctrl⟩, go.ctrl, tx6, tx7⟩
  have topc : (height p).count ≤ 64 := by cases height p <;> decide
  have rows' : AllRows (height p) a t := fun r lo hi =>
    (rows r lo hi).move (high (framePtr r + 24) (by
      have fn := Lazy.frame_nat (j := r) (by omega)
      have off24 : (24 : Word).toNat = 24 := rfl
      rw [BitVec.toNat_add_of_lt (by omega)]; omega))
      (fun _ _ => rfl) rfl
  have st' : LogHeads.FreshDraw.RootState t 0x101040 step := by
    refine ⟨st.layout, st.stepLt, tx6, tx7, ?_, ?_⟩
    · have e := st.leftPtr
      unfold TopSeek.word at e ⊢
      rw [show alignToDword (BitVec.ofNat 64 16) = (16 : Word) from rfl,
        high (0x101040 + 16) (by decide)]
      exact e
    · have e := st.stepVal
      unfold TopSeek.word at e ⊢
      rw [show alignToDword (BitVec.ofNat 64 24) = (24 : Word) from rfl,
        high (0x101040 + 24) (by decide)]
      exact e
  have held' : LogHeads.Scan.Held t (RowUsed (height p) a.c (peer 1 step)) xs e := by
    refine held.frame ?_ ?_
    · simp only [LogHeads.Scan.saved, LogHeads.Scan.cur, tx4, offer.node]
      exact pointer_eq_of_high high (by decide)
    · intro x hx
      have prow := (rows_of_root step).2
      have p28 := plus28 (by omega) (by omega) hx
      exact pointer_eq_of_high high (by omega)
  have tpc : t.pc = (ownerTree p).seek := go.pc.trans (if_pos offer.mode)
  have cut' : At (height p) (ownerTree p) (ownerTop p) a t (.rootPending step xs e) :=
    ⟨rows', tpc, tx4, st', len, held'⟩
  have ok' : OK (height p).value.toNat (usage (height p) a t)
      (reserve (height p).value.toNat 0 .rootPending) (afterOffer b u (q (query u))) :=
    offer_resume ok rfl rfl rfl rfl rfl rfl rfl rfl rfl cntNext costEq
      (by simp only [reserve]; omega)
  refine ⟨entry', menuTable_rebase tab, fun k hk => by rw [patch.degree_eq]; exact degree k hk,
    a, .rootPending step xs e, phys', ret', ?_, cut', ok'⟩
  simp only [Cut.isOffer, Bool.false_eq_true, if_false]
  exact regs'

#print axioms edge_offer_empty
#print axioms offer_selected
#print axioms offer_pair
#print axioms offer_room
#print axioms edge_offer
end Alias29.U2752.LogCap.OwnerWalk
