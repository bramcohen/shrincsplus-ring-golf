import SignLogCapWalkEdgeBack2752
import SignLogCapWalkRootSweep2752

/-! Root edges of the owner walk (CERT.8.2.4.5 of docs/reduction/Carbon3OwnerWalkLive.md):
cut 7b (the direct child returns to the root, `back 1`) and cut 7c (the root
resumes a pending bucket, `rootPending`). Both end in the root sweep of
SignLogCapWalkRootSweep2752: an exhausted bucket advances the root to
`rootFresh (step+1)`, a partner hands the pair to `atOffer`.

Hypotheses: none beyond the live predicate of the cut being left. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout remaining)
open Signer.Scan.Attached.Route (height)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Returned)
open LogHeads.FreshDraw (RootState RootFresh drawChild peerChild)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {z tree t₀ u w : MachineState} {q : Hash} {mark : Mark} {fs : History Place}
  {i j : Nat} {p : Place} {a : Account} {h : Height} {step : Nat}

theorem root_frame : framePtr 1 = 0x101040 := rfl

theorem draw_frame (step : Nat) : drawChild 0x101040 step = framePtr (supplier 1 step) := by
  rcases Nat.mod_two_eq_zero_or_one step with e|e <;> rw [drawChild, supplier, e] <;> decide

theorem peer_frame (step : Nat) : peerChild 0x101040 step = framePtr (peer 1 step) := by
  rcases Nat.mod_two_eq_zero_or_one step with e|e <;> rw [peerChild, peer, e] <;> decide

theorem frame_align {k : Nat} (hk : k < 128) : (framePtr k).toNat % 8 = 0 := by
  rw [Lazy.frame_nat hk]; omega

theorem rows_of_root (step : Nat) : (supplier 1 step = 2 ∨ supplier 1 step = 3) ∧
    (peer 1 step = 2 ∨ peer 1 step = 3) := by
  unfold supplier peer; omega

/-- The two root rows sit at depth `H-1`, the depth of the offer inputs. -/
theorem ownerTop_eq (p : Place) {k : Nat} (hk : k = 2 ∨ k = 3) :
    remaining (height p) k = ownerTop p := by
  have link : Signer.Scan.OwnerPath.height
      (Signer.Scan.PathWire.owner (Signer.Scan.PathWire.profile p)) = (height p).value.toNat := by
    simp only [height,Signer.Scan.PathWire.profile,Signer.Scan.Stores.profileNumber]
    split_ifs <;> rfl
  unfold ownerTop remaining
  unfold Signer.Scan.OwnerPath.height at link
  rcases hk with rfl|rfl <;> (simp only [show Nat.log2 2 = 1 by decide, show Nat.log2 3 = 1 by decide]; omega)

/-- The limit word of a root row is the base of its bucket heads. -/
theorem limit_word {k : Nat} (store : Store h u a.c) (lo : 2 ≤ k) (hi : k ≤ 3) :
    LogHeads.Append.pointer u (framePtr k + 8) = (childLayout h).limit k := by
  have top : 2 ≤ h.count := by cases h <;> decide
  have lim := store.placed.limits k lo (by omega)
  obtain ⟨c2, c3⟩ := root_caps h
  have start := (childLayout h).start
  have st : (childLayout h).prior 3 = (childLayout h).prior 2 + (childLayout h).cap 2 :=
    (childLayout h).step 2 (le_refl 2)
  have wordEq : LogHeads.Append.pointer u (framePtr k + 8) = TopSeek.word u (framePtr k) 8 := by
    rw [TopSeek.word_eq_getWord32 (frame_align (by omega))]
    rfl
  rw [wordEq]
  apply BitVec.eq_of_toNat_eq
  change Heap.limitAt u k = _
  rw [lim]
  unfold LogHeads.Bucket.Site.ChildInsert.Layout.limit
  rw [BitVec.toNat_ofNat]
  unfold LogHeads.Bucket.Site.ChildInsert.Layout.slot LogHeads.Bucket.Site.ChildInsert.Layout.base
  rcases show k = 2 ∨ k = 3 by omega with rfl | rfl <;> omega

/-- The drawn record of the root at half-step `step`. -/
theorem drawn_nat (store : Store h u a.c) (len : Lengths a 1 step 1) (valid : Account.Valid h a) :
    RowUsed h a.c (supplier 1 step) (TopSeek.first u (framePtr (supplier 1 step)) +
      BitVec.ofNat 64 (32 * (step / 2))) := by
  have top : 2 ≤ h.count := by cases h <;> decide
  have rows := (rows_of_root step).1
  have base := store.placed.bases (supplier 1 step) (by omega) (by omega)
  have cap := valid.cap (supplier 1 step) (by omega) (by omega)
  obtain ⟨c2, c3⟩ := root_caps h
  have start := (childLayout h).start
  have st : (childLayout h).prior 3 = (childLayout h).prior 2 + (childLayout h).cap 2 :=
    (childLayout h).step 2 (le_refl 2)
  rw [len.draw] at cap
  have bnd : (childLayout h).base (supplier 1 step) + 32 * (step/2) < 2^40 ∧ step/2 < 12250 := by
    unfold LogHeads.Bucket.Site.ChildInsert.Layout.base
    rcases rows with e|e <;> rw [e] at cap <;> rw [e] <;> omega
  refine ⟨step/2, by rw [len.draw]; omega, by omega, ?_⟩
  change (TopSeek.first u (framePtr (supplier 1 step))).toNat = _ at base
  rw [BitVec.toNat_add, base, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32*(step/2) < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  rfl

theorem drawn_word (store : Store h u a.c) (len : Lengths a 1 step 1)
    (valid : Account.Valid h a) :
    TopSeek.first u (framePtr (supplier 1 step)) + BitVec.ofNat 64 (32 * (step / 2)) =
      BitVec.ofNat 64 ((childLayout h).slot (supplier 1 step) (step/2)) := by
  have top : 2 ≤ h.count := by cases h <;> decide
  have rows := (rows_of_root step).1
  have base := store.placed.bases (supplier 1 step) (by omega) (by omega)
  have cap := valid.cap (supplier 1 step) (by omega) (by omega)
  obtain ⟨c2, c3⟩ := root_caps h
  have start := (childLayout h).start
  have st : (childLayout h).prior 3 = (childLayout h).prior 2 + (childLayout h).cap 2 :=
    (childLayout h).step 2 (le_refl 2)
  rw [len.draw] at cap
  have bnd : (childLayout h).base (supplier 1 step) + 32 * (step/2) < 2^40 ∧ step/2 < 12250 := by
    unfold LogHeads.Bucket.Site.ChildInsert.Layout.base
    rcases rows with e|e <;> rw [e] at cap <;> rw [e] <;> omega
  change (TopSeek.first u (framePtr (supplier 1 step))).toNat = _ at base
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, base, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 32*(step/2) < 2^64), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by unfold LogHeads.Bucket.Site.ChildInsert.Layout.slot; omega)]
  rfl

/-- The root state at a cut whose root control word holds `step`. -/
theorem root_state (store : Store h u a.c) (regs : TreeRegs u) (ctrl : Control u 1 step 0)
    (len : Lengths a 1 step 1) (valid : Account.Valid h a) : RootState u 0x101040 step := by
  have top : 2 ≤ h.count := by cases h <;> decide
  have rows := (rows_of_root step).1
  have cap := valid.cap (supplier 1 step) (by omega) (by omega)
  have caps := root_caps h
  rw [len.draw] at cap
  have small : step < 2^32 := by rcases rows with e|e <;> rw [e] at cap <;> omega
  have left := (store.placed.cells 1 (le_refl 1) (by omega)).inner (by omega)
  refine ⟨LogHeads.FreshDraw.owner_root_valid, small, regs.root, regs.mode, left, ?_⟩
  have e := ctrl.step
  rw [root_frame] at e
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem plus28 {c : Nat → Nat} {r : Nat} {x : Word} (lo : 2 ≤ r) (hi : r ≤ 3)
    (hx : RowUsed h c r x) :
    (x+28).toNat = x.toNat + 28 ∧ 0x104000 ≤ x.toNat ∧ x.toNat < 0x104000 + 72*24500 := by
  have b := used_nat lo hi hx
  refine ⟨?_, b⟩
  rw [BitVec.toNat_add, show (28 : Word).toNat = 28 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem live_facts {c : Nat → Nat} {r : Nat} (lo : 2 ≤ r) (hi : r ≤ 3) :
    (∀ x, RowUsed h c r x → (0x10105c : Word) ≠ x+28) ∧
    (∀ x, RowUsed h c r x → ((x+28).truncate 32).zeroExtend 64 = x+28) ∧
    (∀ x, RowUsed h c r x → x+28 ≠ 0) := by
  refine ⟨fun x hx e => ?_, fun x hx => ?_, fun x hx e => ?_⟩
  · have b := plus28 lo hi hx
    have n := congrArg BitVec.toNat e
    rw [b.1, show (0x10105c : Word).toNat = 0x10105c from rfl] at n
    omega
  · have b := plus28 lo hi hx
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, b.1]
    omega
  · have b := plus28 lo hi hx
    have n := congrArg BitVec.toNat e
    rw [b.1] at n
    simp at n

theorem tag_valid {c : Nat → Nat} {r : Nat} {x : Word} (lo : 2 ≤ r) (hi : r ≤ 3)
    (hx : RowUsed h c r x) : accessValid (x+24) 4 = true := by
  have b := used_nat lo hi hx
  obtain ⟨m, _, _, eq⟩ := hx
  have num : (x+24).toNat = x.toNat+24 := by
    rw [BitVec.toNat_add, show (24 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  have al : x.toNat % 4 = 0 := by
    rw [eq]
    unfold LogHeads.Bucket.Site.ChildInsert.Layout.slot LogHeads.Bucket.Site.ChildInsert.Layout.base
    omega
  apply accessValid_of_nat <;> rw [num] <;> (try unfold MEMORY_BYTES) <;> omega

theorem row_depth {c : Nat → Nat} {r : Nat} {x : Word} (hr : r = 2 ∨ r = 3)
    (hx : RowUsed (height p) c r x) :
    AtDepth (childLayout (height p)) c (remaining (height p)) (ownerTop p) x := by
  obtain ⟨m, hm, cap, eq⟩ := hx
  exact ⟨r, m, by omega, hm, cap, eq, ownerTop_eq p hr⟩

theorem regs_split (z : Reg) (hz : z ∉ Reg.x1 :: TopSeek.scratch) :
    z ∉ [.x1,.x16,.x21,.x23] ∧ z ∉ TopSeek.scratch ∧ z ∉ [.x1,.x16,.x17,.x18,.x21,.x23] := by
  revert hz; cases z <;> decide

/-- The root tail: from the root scan call at `loc l.seek 38`, reached from `u` in
`k` cycles without a memory change, to `rootFresh (step+1)` or `atOffer step`. -/
theorem root_tail {b : Budget} {R k : Nat} {xs : List Word} {d : Word}
    (phys : Physical (height p) q t₀ a u) (ret : Retained z tree q mark fs i j p t₀ u)
    (regs : TreeRegs u) (rows : AllRows (height p) a u) (len : Lengths a 1 step 1)
    (pre : Steps SignerLog.image u k k w) (kept : TopSeek.Kept u w)
    (wpc : w.pc = TopSeek.loc (ownerTree p).seek 38) (st : RootState w 0x101040 step)
    (x4 : w.getReg .x4 = 0x101040) (x13 : w.getReg .x13 = BitVec.ofNat 64 step)
    (x20 : w.getReg .x20 = TopSeek.first u (framePtr (supplier 1 step)) +
      BitVec.ofNat 64 (32 * (step / 2)))
    (limit : LogHeads.Scan.saved w = 0 → accessValid (w.getReg .x8 + 8) 4 = true)
    (suf : LogHeads.Scan.Suffix w (RowUsed (height p) a.c (peer 1 step)) xs d)
    (ok : OK (height p).value.toNat (usage (height p) a u) R b)
    (fee : k + 19 + 64*(height p).value.toNat ≤ R) (kpos : 0 < k) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  have top : 2 ≤ (height p).count := by cases height p <;> decide
  have topc : (height p).count ≤ 64 := by cases height p <;> decide
  have prow := (rows_of_root step).2
  have srow := (rows_of_root step).1
  have drawn := drawn_nat phys.store len phys.valid
  rw [← x20] at drawn
  have next : step + 1 < 2^32 := by
    have cap := phys.valid.cap (supplier 1 step) (by omega) (by omega)
    obtain ⟨c2, c3⟩ := root_caps (height p)
    rw [len.draw] at cap
    rcases srow with e|e <;> rw [e] at cap <;> omega
  obtain ⟨apart, fits, nz⟩ := live_facts (h := height p) (c := a.c) (r := peer 1 step)
    (by omega) (by omega)
  have memW (x : Word) : w.getMem x = u.getMem x := by
    unfold MachineState.getMem; rw [kept.mem]
  rcases RootSweep.sweep wpc st x4 x13 next (tag_valid (by omega) (by omega) drawn) limit suf
      apart fits nz with ⟨_, t, n, run, cost, tpc, fresh, _, tmem, tregs⟩ |
      ⟨x, ys, _, hx, t, n, run, cost, tpc, st', tx4, placed, held, tmem, tregs⟩
  · have ow : OneWord 1 u t := by
      intro x hx
      rw [tmem x hx]
      exact memW x
    have regsP : RegsPreserved (.x1 :: TopSeek.scratch) u t := by
      intro z hz
      obtain ⟨h1, h2, _⟩ := regs_split z hz
      rw [tregs z h1 h2]
      exact kept.regs z h2
    have phys' := phys.anyCursor (le_refl 1) (by omega) ow phys.valid rfl
    have ret' := ret.cursor (by decide) ow
    have regs' := regs.cursor (by decide) ow regsP
    have rows' : AllRows (height p) a t := fun r lo hi =>
      (rows r lo hi).move (ow _ (frame24_ne (by omega) (by decide) (by omega)))
        (fun _ _ => rfl) rfl
    have cut' : At (height p) (ownerTree p) (ownerTop p) a t (.rootFresh (step+1)) :=
      ⟨rows', tpc, fresh, len.next⟩
    have same := ow.sums (by decide) (height p) a
    have pay := spend_plain (n := k+n) (y := usage (height p) a t)
      (r' := reserve (height p).value.toNat 0 .rootFresh) ok (by rw [same]) (by rw [same])
      (by rw [same]) (by rw [same]; simp only [phi, reserve]; omega)
    refine Edge.step .plain (k+n) _ pay (by simp only [Ticket.fee, Budget.fuel]; omega)
      (.steps (o := 0) (pre.trans run) (.next (.inr ?_)))
    refine ⟨a, .rootFresh (step+1), phys', ret', ?_, cut', ok_least _ _ _⟩
    simp only [Cut.isOffer, Bool.false_eq_true, if_false]
    exact regs'
  · have ow : OneWord 1 u t := by
      intro y hy
      have e : t.getMem y = (w.setWord32 0x10105c ((x+28).truncate 32)).getMem y := by
        unfold MachineState.getMem; rw [tmem]
      rw [e, WordMem.setWord32_eq, MachineState.getMem_setMem_ne (by
        intro eq; apply hy; rw [eq]; decide)]
      exact memW y
    have regsK (z : Reg) (hz : z ∉ [.x1,.x16,.x17,.x18,.x21,.x23]) (hs : z ∉ TopSeek.scratch) :
        t.getReg z = u.getReg z := (tregs z hz).trans (kept.regs z hs)
    have phys' := phys.anyCursor (le_refl 1) (by omega) ow phys.valid rfl
    have ret' := ret.cursor (by decide) ow
    have rows' : AllRows (height p) a t := fun r lo hi =>
      (rows r lo hi).move (ow _ (frame24_ne (by omega) (by decide) (by omega)))
        (fun _ _ => rfl) rfl
    have offer : OfferRegs t₀ t :=
      ⟨(regsK .x2 (by decide) (by decide)).trans regs.ready.stack,
        (regsK .x3 (by decide) (by decide)).trans regs.ctrl, tx4, st'.rootReg, st'.lazyMode,
        (regsK .x27 (by decide) (by decide)).trans regs.ready.radix,
        (ow.far (by decide) (Or.inl (by decide))).trans (regs.ready.ctrl.trans ret.pos)⟩
    have dx := row_depth (p := p) (by omega) drawn
    have px := row_depth (p := p) (by omega) hx
    have deps : AtDepth (childLayout (height p)) a.c (remaining (height p)) (ownerTop p)
        (t.getReg .x17) ∧ AtDepth (childLayout (height p)) a.c (remaining (height p)) (ownerTop p)
        (t.getReg .x18) := by
      by_cases zero : w.getReg .x14 = 0
      · obtain ⟨e17, e18⟩ := placed.1 zero
        rw [e17, e18]; exact ⟨dx, px⟩
      · obtain ⟨e17, e18⟩ := placed.2 zero
        rw [e17, e18]; exact ⟨px, dx⟩
    have cut' : At (height p) (ownerTree p) (ownerTop p) a t (.atOffer step ys d) :=
      ⟨rows', tpc, st', len, held, deps.1, deps.2⟩
    have same := ow.sums (by decide) (height p) a
    have pay := spend_plain (n := k+n) (y := usage (height p) a t)
      (r' := reserve (height p).value.toNat 0 .atOffer) ok (by rw [same]) (by rw [same])
      (by rw [same]) (by rw [same]; simp only [phi, reserve]; omega)
    refine Edge.step .plain (k+n) _ pay (by simp only [Ticket.fee, Budget.fuel]; omega)
      (.steps (o := 0) (pre.trans run) (.next (.inr ?_)))
    refine ⟨a, .atOffer step ys d, phys', ret', ?_, cut', ok_least _ _ _⟩
    simp only [Cut.isOffer, if_true]
    exact offer

/-- Cut 7b: the direct child returns to the root. -/
theorem edge_back_root {b : Budget} {depth : Nat}
    (phys : Physical (height p) q t₀ a u) (ret : Retained z tree q mark fs i j p t₀ u)
    (regs : TreeRegs u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.back 1 depth step))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat depth .rootBack) b) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  obtain ⟨_, others, pc, x4, _, hi, ctrl, len, _, tag⟩ := cut
  obtain ⟨lab, tagEq⟩ := tag rfl
  have top : 2 ≤ (height p).count := by cases height p <;> decide
  have prow := (rows_of_root step).2
  have srow := (rows_of_root step).1
  have rows : AllRows (height p) a u := fun r lo hi' => others r lo hi' (by omega)
  have st := root_state phys.store regs ctrl len phys.valid
  have curZero : TopSeek.word u 0x101040 28 = 0 := by
    have e := ctrl.cur; rw [root_frame] at e; exact e
  have atChild : u.getReg .x4 = drawChild 0x101040 step := x4.trans (draw_frame step).symm
  have parentLink : TopSeek.word u (drawChild 0x101040 step) 20 = 0x101040 := by
    have e := (phys.store.placed.cells (supplier 1 step) (by omega) (by omega)).parent
    rw [supplier_half] at e
    rw [draw_frame]; exact e
  have pc' : u.pc = TopSeek.loc (LogHeads.Bucket.Site.owner (ownerTree p)).seek 18 := by
    rw [RootSweep.seek_eq]; exact pc
  obtain ⟨w, run, wpc, fresh, _, x8, x13, _, _, x20, kept⟩ :=
    LogHeads.FreshDraw.child_return_fresh_scan
      (LogHeads.Bucket.Site.rootWindow (.owner (ownerTree p))) pc' st curZero atChild parentLink
  have wpc' : w.pc = TopSeek.loc (ownerTree p).seek 38 := by rw [wpc, RootSweep.seek_eq]
  rw [draw_frame] at x20
  have memW (x : Word) : LogHeads.Append.pointer w x = LogHeads.Append.pointer u x := by
    simp only [LogHeads.Append.pointer, WordMem.getWord32_eq, MachineState.getMem, kept.mem]
  have limit : LogHeads.Scan.saved w = 0 → accessValid (w.getReg .x8 + 8) 4 = true := by
    intro _
    rw [x8, peer_frame]
    rcases prow with e|e <;> rw [e] <;> decide
  have heads : ∃ ps ends, Heads u (LogHeads.Bucket.Site.head ((childLayout (height p)).limit
      (peer 1 step))) (RowUsed (height p) a.c (peer 1 step)) ps ends := by
    rcases prow with e|e <;> rw [e]
    · exact phys.heads2
    · exact phys.heads3
  obtain ⟨ps, ends, hd⟩ := heads
  have hw := hd.move (t := w) (fun _ => memW _) (fun _ _ => memW _)
  have zero : LogHeads.Scan.saved w = 0 := by
    have e := fresh.curZero
    rw [TopSeek.word_eq_getWord32 (by decide)] at e
    rw [LogHeads.Scan.saved, LogHeads.Scan.cur, fresh.atRootReg]
    exact e
  have slot : LogHeads.Scan.firstSlot w =
      LogHeads.Bucket.Site.head ((childLayout (height p)).limit (peer 1 step)) lab := by
    rw [LogHeads.Scan.firstSlot, LogHeads.Scan.label, x8, peer_frame, memW, memW,
      limit_word phys.store (by omega) (by omega), x20, drawn_word phys.store len phys.valid,
      tagEq]
    rfl
  have suf := LogHeads.Scan.start hw.bank lab zero slot
  exact root_tail phys ret regs rows len run kept wpc' fresh.toRootState fresh.atRootReg x13 x20
    limit suf ok (by simp only [reserve]; omega) (by omega)

/-- Cut 7c: the root resumes a pending bucket. -/
theorem edge_pending {b : Budget} {xs : List Word} {d : Word}
    (phys : Physical (height p) q t₀ a u) (ret : Retained z tree q mark fs i j p t₀ u)
    (regs : TreeRegs u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.rootPending step xs d))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .rootPending) b) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  obtain ⟨rows, pc, x4, st, len, held⟩ := cut
  have pc' : u.pc = (LogHeads.Bucket.Site.owner (ownerTree p)).seek := by
    rw [RootSweep.seek_eq]; exact pc
  have curNz : TopSeek.word u 0x101040 28 ≠ 0 := by
    have e := held.nz
    rw [LogHeads.Scan.saved, LogHeads.Scan.cur, x4] at e
    rw [TopSeek.word_eq_getWord32 (by decide)]
    exact e
  obtain ⟨w, run, wpc, st', x4', _, _, x13, _, x20, kept⟩ :=
    LogHeads.FreshDraw.reload_resumed_with_step
      (LogHeads.Bucket.Site.rootWindow (.owner (ownerTree p))) pc' st x4 curNz
  have wpc' : w.pc = TopSeek.loc (ownerTree p).seek 38 := by rw [wpc, RootSweep.seek_eq]
  rw [draw_frame] at x20
  have suf : LogHeads.Scan.Suffix w (RowUsed (height p) a.c (peer 1 step)) xs d := by
    have hw := held.frame (t := w) (by
        simp only [LogHeads.Scan.saved, LogHeads.Scan.cur, x4, x4', LogHeads.Append.pointer,
          WordMem.getWord32_eq, MachineState.getMem, kept.mem])
      (fun _ _ => by simp only [LogHeads.Append.pointer, WordMem.getWord32_eq,
        MachineState.getMem, kept.mem])
    exact hw.toSuffix
  exact root_tail phys ret regs rows len run kept wpc' st' x4' x13 x20
    (fun e => absurd e (by
      have e' := held.nz
      simp only [LogHeads.Scan.saved, LogHeads.Scan.cur, x4, x4', LogHeads.Append.pointer,
        WordMem.getWord32_eq, MachineState.getMem, kept.mem] at e' ⊢
      exact e'))
    suf ok (by simp only [reserve]; omega) (by omega)

/-- Cut 7a: a fresh root descends to the child it draws from. -/
theorem edge_fresh {b : Budget}
    (phys : Physical (height p) q t₀ a u) (ret : Retained z tree q mark fs i j p t₀ u)
    (regs : TreeRegs u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.rootFresh step))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat 0 .rootFresh) b) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  obtain ⟨rows, pc, fresh, len⟩ := cut
  have top : 2 ≤ (height p).count := by cases height p <;> decide
  have four : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have pc' : u.pc = (LogHeads.Bucket.Site.owner (ownerTree p)).seek := by
    rw [RootSweep.seek_eq]; exact pc
  obtain ⟨t, run, tpc, x4, _, _, _, _, _, kept, _, _⟩ :=
    LogHeads.FreshDraw.root_fresh_descend
      (LogHeads.Bucket.Site.rootWindow (.owner (ownerTree p))) pc' fresh
  have ow : OneWord 1 u t := fun x _ => by unfold MachineState.getMem; rw [kept.mem]
  have regsP : RegsPreserved (.x1 :: TopSeek.scratch) u t := fun z hz =>
    kept.regs z (regs_split z hz).2.1
  have phys' := phys.anyCursor (le_refl 1) (by omega) ow phys.valid rfl
  have ret' := ret.cursor (by decide) ow
  have regs' := regs.cursor (by decide) ow regsP
  have ctrl : Control t 1 step 0 := by
    have s := fresh.stepWord
    have c := fresh.curZero
    constructor
    · rw [root_frame]; unfold TopSeek.word at s ⊢
      rw [MachineState.getMem, kept.mem]; exact s
    · rw [root_frame]; unfold TopSeek.word at c ⊢
      rw [MachineState.getMem, kept.mem]; exact c
  have rows' : AllRows (height p) a t := fun r lo hi =>
    (rows r lo hi).move (ow _ (by intro e; exact absurd e (by
      have topc : (height p).count ≤ 64 := by cases height p <;> decide
      exact frame24_ne (by omega) (by decide) (by omega))))
      (fun _ _ => rfl) rfl
  have wait : Waiting (height p) a t 1 step := ⟨⟨le_refl 1, by omega⟩, ctrl, len, fun h => by omega⟩
  have cut' : At (height p) (ownerTree p) (ownerTop p) a t (.seek (supplier 1 step) 0) :=
    ⟨Stack.push Stack.root wait, rows', tpc.trans (RootSweep.seek_eq _),
      x4.trans (draw_frame step)⟩
  have same := ow.sums (by decide) (height p) a
  have pay := spend_plain (n := 13) (y := usage (height p) a t)
    (r' := reserve (height p).value.toNat 1 .seek) ok (by rw [same]) (by rw [same])
    (by rw [same]) (by rw [same]; simp only [phi, reserve]; omega)
  refine Edge.step .plain 13 _ pay (by simp [Ticket.fee, Budget.fuel])
    (.steps (o := 0) run (.next (.inr ?_)))
  refine ⟨a, .seek (supplier 1 step) 0, phys', ret', ?_, cut', ok_least _ _ _⟩
  simp only [Cut.isOffer, Bool.false_eq_true, if_false]
  exact regs'

#print axioms draw_frame
#print axioms peer_frame
#print axioms ownerTop_eq
#print axioms limit_word
#print axioms drawn_nat
#print axioms root_state
#print axioms root_tail
#print axioms drawn_word
#print axioms edge_back_root
#print axioms edge_pending
#print axioms edge_fresh
end Alias29.U2752.LogCap.OwnerWalk
