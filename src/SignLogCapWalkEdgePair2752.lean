import SignLogCapWalkEdgeSeekTip2752
import SignLogCapWalkDeepSave2752
import SignLogCapWalkIndexed2752
import SignLogCapWalkPublish2752

/-! Owner-walk edge rules for the pair cut:
* `edge_pair_deep` (CERT.8.2.4.3): `4 ≤ r`, via `Slots.deep` + `Store.save`.
* `edge_pair_indexed` (CERT.8.2.4.4): `r < 4`, via `Slots.insert` + `publish`
  (+ `miss` / `Miss.returned` on bucket refusal).

Hypotheses: none. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout remaining parentMod)
open Signer.Scan.Stores.OwnerOffer (Entry count)
open Signer.Scan.Attached.Route (height)
open LogHeads.Bucket (Site)
open LogHeads.Bucket.Site (ChildReady ControlMemory Inserted head)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Layout PairMemory
  slotsF tipsL testsQ probesT cutKey cutTag cutKept cutReg pending decoded rowTag)
open OwnerMatched (request)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Retry Returned)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {z tree t₀ s t u : MachineState} {q : Hash} {mark : Mark}
  {fs : History Place} {i j r depth step off : Nat} {p : Place} {h : Height}
  {a : Account} {b : Budget}

private theorem remaining_succ (lo : 2 ≤ r) (hi : r < h.count) :
    remaining h r = (remaining h r - 1) + 1 := by
  have hc := height_count_pow h
  have lt : r.log2 < h.value.toNat := (Nat.log2_lt (by omega)).mpr (by omega)
  unfold remaining
  omega

private theorem parentMod_root_child (h : Height) (lo : 2 ≤ r) (hi : r < 4) :
    parentMod h r = 128 := by
  have hd : r / 2 = 1 := by omega
  unfold parentMod
  rw [hd]
  cases h <;> decide

private theorem owner_miss_eq (p : Place) :
    (height p).miss = (ownerTree p).pc 55 := by
  rw [ownerTree_eq]
  cases height p <;> rfl

/-- Edge rule for the `.pair r depth step off` cut with `4 ≤ r` (CERT.8.2.4.3). -/
theorem edge_pair_deep
    (phys : Physical (height p) q t₀ a u)
    (ret : Retained z tree q mark fs i j p t₀ u)
    (regs : TreeRegs u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.pair r depth step off))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat (depth+1) .pair) b)
    (deep : 4 ≤ r) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  set h := height p
  set H := h.value.toNat
  set l := ownerTree p
  obtain ⟨stk, oth, pc, ptr, lo, hi, room, restR, left, right⟩ := cut
  obtain ⟨pr, pstep, rEq, stk', wait, _, _⟩ := stk.pop_info
  have prGe : 2 ≤ pr := by unfold supplier at rEq; omega
  have high : r < 2*h.count := by omega
  have size := (Heap.width h).2
  obtain ⟨pair, tab⟩ := phys.store.pair lo hi ptr regs.root regs.ready room left right
  have cell := phys.store.placed.cells r (by omega) high
  obtain ⟨installed, base⟩ := cell.installedNode lo high ptr regs.root
  have start := base.trans (phys.store.placed.bases r lo high)
  have pos := (Heap.slot_eq ptr).trans (phys.store.placed.window lo high).endEq
  have remEq := remaining_succ (h := h) lo hi
  obtain ⟨t, tw, leg, st, _, pcT, rt', x4, x7, x6, x3, ct', ft', ctrl, slots'⟩ :=
    phys.store.slots.deep lo room remEq pc pair tab (installed.deep deep) installed.bounds.1
      installed.bounds.2 regs.mode regs.ready phys.cache phys.frozen start pos left right
  have node := x4.trans ptr
  have validSlot : Entry (TopHash.slot u) :=
    (childLayout h).pool.entry _ ⟨r, a.c r, lo, room, pos⟩
  have keepAbove (x : Word) (xlo : 0x2060 ≤ x.toNat) (xne : x ≠ framePtr r)
      (xout : x.toNat < (TopHash.slot u).toNat ∨ (TopHash.slot u).toNat + 32 ≤ x.toNat)
      (xold : ∀ k, tw = some k → x ≠ HT3.Matched.old u k + 24) :
      t.getMem x = u.getMem x :=
    st.keep x xlo (by rw [ptr]; exact xne) xout xold
  have oldInRow (k : Nat) (hk : tw = some k) :
      (childLayout h).base r ≤ (HT3.Matched.old u k + 24).toNat ∧
      (HT3.Matched.old u k + 24).toNat < (childLayout h).base r + 32 * a.c r := by
    have klt := st.twinLt k hk
    have used := (childLayout h).old_used lo room start klt
    have e := ((childLayout h).used_pool a.c).entry _ used
    unfold Entry at e
    have off24 : (24 : Word).toNat = 24 := rfl
    have oldNat : (HT3.Matched.old u k).toNat = (childLayout h).base r + 32 * k := by
      have fit : (BitVec.ofNat 64 (32 * k)).toNat = 32 * k := by
        have rng := (childLayout h).range lo (lt_trans klt room)
        unfold Layout.slot at rng
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have rng := (childLayout h).range lo (lt_trans klt room)
      unfold Layout.slot at rng
      rw [HT3.Matched.old, BitVec.toNat_add_of_lt (by omega), start, fit]
    rw [BitVec.toNat_add_of_lt (by omega), oldNat]
    omega
  have upd : Heap.Update u t r 1 := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · have first := st.startEq
      rw [TopHash.start, TopHash.start, node, ptr] at first
      exact first
    · rw [← Heap.slot_eq node, ← Heap.slot_eq ptr]
      exact st.endEq
    · intro x xlo xhi xne _
      apply keepAbove x (by omega) xne (.inl (by unfold Entry at validSlot; omega))
      intro k hk eq
      have rng := oldInRow k hk
      have bl := ((childLayout h).range lo room).1
      unfold Layout.slot at bl
      rw [eq] at xhi
      omega
  have memOut : ∀ x : Word, x.toNat < 0x1928 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨
      0x800000 ≤ x.toNat ∨ x = 0x100000 → t.getMem x = u.getMem x := by
    intro x hx
    rcases hx with h1 | h2 | h3 | rfl
    · exact ctrl x (by unfold LogHeads.Bucket.Site.controlAddr; left; exact h1)
    · have rfn := Lazy.frame_nat (j := r) (by omega)
      have slLo := validSlot.1
      have bl := ((childLayout h).range lo room).1
      unfold Layout.slot at bl
      apply keepAbove x h2.1
        (fun eq => by have := congrArg BitVec.toNat eq; rw [rfn] at this; omega)
        (.inl (by omega))
      intro k hk eq
      have rng := oldInRow k hk
      rw [eq] at h2
      omega
    · have rfn := Lazy.frame_nat (j := r) (by omega)
      have slHi := validSlot.2.1
      have rngR := (childLayout h).range lo room
      unfold Layout.slot at rngR
      apply keepAbove x (by omega)
        (fun eq => by have := congrArg BitVec.toNat eq; rw [rfn] at this; omega)
        (.inr (by omega))
      intro k hk eq
      have rng := oldInRow k hk
      rw [eq] at h3
      omega
    · exact ctrl 0x100000 (by unfold LogHeads.Bucket.Site.controlAddr; right; right; right; right; left; rfl)
  obtain ⟨ret', cnt', pad'⟩ := ret.move memOut
  have memBelow : ∀ x : Word, 0x104000 ≤ x.toNat → x.toNat < (childLayout h).base r →
      t.getMem x = u.getMem x := by
    intro x xlo xhi
    have rfn := Lazy.frame_nat (j := r) (by omega)
    have slEq : (TopHash.slot u).toNat = (childLayout h).base r + 32 * a.c r := pos
    apply keepAbove x (by omega)
      (fun eq => by have := congrArg BitVec.toNat eq; rw [rfn] at this; omega)
      (.inl (by omega))
    intro k hk eq
    have rng := oldInRow k hk
    rw [eq] at xhi
    omega
  obtain ⟨ps2, ends2, hd2⟩ := phys.heads2
  obtain ⟨ps3, ends3, hd3⟩ := phys.heads3
  have hd2' := heads_keep_above hd2 le_rfl (by decide) deep memBelow
  have hd3' := heads_keep_above hd3 (by decide) le_rfl deep memBelow
  have valid' := phys.valid.valid_bump lo high room
  have store'' : Store h t (a.bump r).c := by
    simpa only [bump_eq] using phys.store.save lo high room upd slots'
  have phys' : Physical h q t₀ (a.bump r) t :=
    ⟨valid', store'', ⟨ps2, ends2, hd2'⟩, ⟨ps3, ends3, hd3'⟩, ct', ft'⟩
  have regs' : TreeRegs t :=
    ⟨rt', x3.trans regs.ctrl, x6.trans regs.root, x7⟩
  have keepFrame (x : Nat) (xhi : x < h.count) :
      t.getMem (framePtr x + 24) = u.getMem (framePtr x + 24) := by
    have xlt : x < 128 := by omega
    have rlt : r < 128 := by omega
    have fn := Lazy.frame_nat xlt
    have off24 : (24 : Word).toNat = 24 := rfl
    apply keepAbove (framePtr x + 24)
      (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
      (fun eq => by
        have e := congrArg BitVec.toNat eq
        rw [BitVec.toNat_add_of_lt (by omega), fn, Lazy.frame_nat rlt] at e
        omega)
      (.inl (by rw [BitVec.toNat_add_of_lt (by omega)]; have := validSlot.1; omega))
    intro k hk eq
    have rng := oldInRow k hk
    have bl := ((childLayout h).range lo room).1
    unfold Layout.slot at bl
    have e := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add_of_lt (by omega)] at e
    omega
  have stk'' : Stack h (a.bump r) t pr depth :=
    stk'.move (fun x hx => keepFrame x (by have := wait.inner; omega))
      (fun x hx => by
        simp only [Account.bump]
        have ne : x ≠ r := by rw [rEq]; unfold supplier; omega
        rw [if_neg ne])
      (fun _ _ => rfl)
  have oth'' : Others h (a.bump r) t pr := by
    intro x xlo xhi xne
    by_cases xr : x = r
    · subst x
      refine restR.move (keepFrame r hi) (fun y hy => ?_) rfl
      simp only [Account.bump]
      have ne : y ≠ r := by omega
      rw [if_neg ne]
    · refine (oth x xlo xhi xr).move (keepFrame x xhi) (fun y hy => ?_) rfl
      simp only [Account.bump]
      have ne : y ≠ r := by rw [rEq]; unfold supplier; omega
      rw [if_neg ne]
  have ptrT : t.getReg .x4 = framePtr (supplier pr pstep) := node.trans (by rw [rEq])
  have ctrlT : Control t pr pstep 0 := wait.ctrl.move (keepFrame pr wait.inner.2)
  have lenT : Lengths (a.bump r) pr pstep 1 := by rw [rEq]; exact wait.len.bump
  have deepT : 2 ≤ pr → (a.bump r).swept pr = tested pstep 0 ∧
      (a.bump r).c pr < (childLayout h).cap pr := by
    intro h2
    have wd := wait.deep h2
    have ne : pr ≠ r := by rw [rEq]; unfold supplier; omega
    simp only [Account.bump, if_neg ne]
    exact wd
  have atT : At h l (ownerTop p) (a.bump r) t (.back pr depth pstep) :=
    ⟨stk'', oth'', pcT, ptrT, wait.inner.1, wait.inner.2, ctrlT, lenT, deepT,
      fun h1 => absurd h1 (by omega)⟩
  have phaseEq : (Cut.back pr depth pstep).phase = .back := by
    unfold Cut.phase
    split
    next eq => cases eq; omega
    next => rfl
  have usg := usage_bump_internal (a := a) (s := u) (t := t) lo hi
  have ub := usage_bounds (s := t) valid'
  have dle : depth + 1 ≤ H := by
    have pw := stk.pow
    have hc := height_count_pow h
    have : 2 ^ (depth + 1) < 2 ^ H := by omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
    omega
  have pay := spend_pair ok (y := usage h (a.bump r) t) (r' := reserve H depth .back)
    (n := 7*a.c r + 72) usg.1 ub.1 usg.2.1 (by simp only [usage, cnt'])
    (by
      have hcnt : (usage h (a.bump r) t).cnt = (usage h a u).cnt := by simp only [usage, cnt']
      have hpad : (usage h (a.bump r) t).pad = (usage h a u).pad := by simp only [usage, pad']
      have htw := usg.2.2.2.1
      rw [if_pos deep] at htw
      have hidx := usg.2.2.2.2
      rw [if_neg (by omega : ¬ r < 4)] at hidx
      unfold phi reserve at *
      omega)
  have blk : (1 : Nat) = (Ticket.pair.fee (7*a.c r + 72)).blocks := by decide
  refine edge_of_leg (tag := .pair) leg pay
    (by unfold Budget.fuel Budget.blocks Ticket.fee; omega) blk ?_
  refine ⟨a.bump r, .back pr depth pstep, phys', ret', regs', atT, ?_⟩
  rw [Cut.depth, phaseEq]
  exact ok_least H _ _

/-- Edge rule for the `.pair r depth step off` cut with `r < 4` (CERT.8.2.4.4). -/
theorem edge_pair_indexed
    (phys : Physical (height p) q t₀ a u)
    (ret : Retained z tree q mark fs i j p t₀ u)
    (regs : TreeRegs u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.pair r depth step off))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat (depth+1) .pair) b)
    (root : r < 4) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  set h := height p
  set H := h.value.toNat
  set l := ownerTree p
  obtain ⟨stk, oth, pc, ptr, lo, hi, room, restR, left, right⟩ := cut
  obtain ⟨pr, pstep, rEq, stk', wait, _, _⟩ := stk.pop_info
  have pr1 : pr = 1 := by have := wait.inner.1; unfold supplier at rEq; omega
  subst pr1
  have d0 : depth = 0 := stk'.bounds.2.2.mpr rfl
  subst d0
  have high : r < 2*h.count := by omega
  have size := (Heap.width h).2
  have rc := root_caps h
  have capR : (childLayout h).cap r = 12250 := by
    rcases (by omega : r = 2 ∨ r = 3) with e | e <;> [rw [e]; rw [e]] <;> [exact rc.1; exact rc.2]
  obtain ⟨pair, tabRaw⟩ := phys.store.pair lo hi ptr regs.root regs.ready room left right
  have tab : HT3.Matched.Table u (a.c r) 128 := by
    rw [parentMod_root_child h lo root] at tabRaw
    exact tabRaw
  have pos := (Heap.slot_eq ptr).trans (phys.store.placed.window lo high).endEq
  have remEq := remaining_succ (h := h) lo hi
  obtain ⟨t, legIns, pcT, fresh, x16, rt', ct', ft', same, x8, tail0, slots'⟩ :=
    phys.store.slots.insert lo room remEq pc pair tab regs.ready phys.cache phys.frozen pos left right
  have tReg := cutReg fresh
  have tx4 : t.getReg .x4 = framePtr r := tReg.2.2.1.trans ptr
  have tx7 : t.getReg .x7 = 0 := tReg.2.2.2.trans regs.mode
  have tx6 : t.getReg .x6 = 0x101040 := (cutKept fresh .x6 (by decide)).trans regs.root
  have tx3 : t.getReg .x3 = 0x100000 := (cutKept fresh .x3 (by decide)).trans regs.ctrl
  have tx2 : t.getReg .x2 = 0x18d0 := rt'.stack
  have spanT : TopSeek.Span (t.getReg .x4) 64 := by rw [tx4]; exact Lazy.frame_span (by omega)
  have nearT : LogHeads.Append.parent t = t.getReg .x6 := by
    have parU : TopSeek.word u (framePtr r) 20 = 0x101040 := by
      have cp := (phys.store.placed.cells r (by omega) high).parent
      rw [show r / 2 = 1 by omega] at cp
      exact cp
    have fn := Lazy.frame_nat (j := r) (by omega)
    have al : (framePtr r).toNat % 8 = 0 := by rw [fn]; omega
    have m16 : t.getMem (framePtr r + 16) = u.getMem (framePtr r + 16) := by
      apply same.frames
      · rw [BitVec.toNat_add_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add_of_lt (by omega)]; omega
    rw [LogHeads.Append.parent, tx4, tx6]
    change LogHeads.Append.pointer t (framePtr r + BitVec.ofNat 64 20) = 0x101040
    rw [← TopSeek.word_eq_getWord32 al t 20, TopSeek.word,
      show alignToDword (BitVec.ofNat 64 20) = (16 : Word) from rfl, m16]
    exact parU
  let k : Fin 128 := rowTag 0 (decoded (q (request u)))
  have x16k : t.getReg .x16 = BitVec.ofNat 64 k.val := cutKey tab x16
  have tagT := cutTag fresh same.valid
  have bktEq : LogHeads.Append.bucket t = head ((childLayout h).limit r) k := by
    have fn := Lazy.frame_nat (j := r) (by omega)
    have al : (framePtr r).toNat % 8 = 0 := by rw [fn]; omega
    have m8 : t.getMem (framePtr r + 8) = u.getMem (framePtr r + 8) := by
      apply same.frames
      · rw [BitVec.toNat_add_of_lt (by omega)]; omega
      · rw [BitVec.toNat_add_of_lt (by omega)]; omega
    have limU : TopSeek.word u (framePtr r) 8 = (childLayout h).limit r := by
      have lu := phys.store.placed.limits r lo high
      unfold Heap.limitAt at lu
      apply BitVec.eq_of_toNat_eq
      rw [lu]
      have rng := (childLayout h).limit_room lo capR
      unfold Layout.limit Layout.slot
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [LogHeads.Append.bucket, tx4, x16k]
    change LogHeads.Append.pointer t (framePtr r + BitVec.ofNat 64 8) + _ = _
    rw [← TopSeek.word_eq_getWord32 al t 8, TopSeek.word,
      show alignToDword (BitVec.ofNat 64 8) = (8 : Word) from rfl, m8]
    rw [show TopSeek.word u (framePtr r) 8 = (childLayout h).limit r from limU]
    rfl
  obtain ⟨ps2, ends2, hd2⟩ := phys.heads2
  obtain ⟨ps3, ends3, hd3⟩ := phys.heads3
  obtain ⟨hd2T, apart2⟩ := hd2.allocated le_rfl rc.1 same lo room pos (fun _ hx => hx.used le_rfl)
  obtain ⟨hd3T, apart3⟩ := hd3.allocated (by decide) rc.2 same lo room pos (fun _ hx => hx.used (by decide))
  have valid' := phys.valid.valid_bump lo high room
  have usgU := usage_bump_internal (a := a) (s := u) (t := u) lo hi
  have ubU := usage_bounds (s := u) valid'
  -- Dispatch on the active chain (row 2 or row 3)
  have activeChain : ∃ (xs : List Word) (d : Word),
      LogHeads.Append.Chain t (LogHeads.Append.bucket t) xs d ∧
      ((r = 2 ∧ xs = ps2 k ∧ d = ends2 k) ∨ (r = 3 ∧ xs = ps3 k ∧ d = ends3 k)) := by
    rw [bktEq]
    rcases (by omega : r = 2 ∨ r = 3) with r2 | r3
    · subst r2; exact ⟨ps2 k, ends2 k, hd2T.bank.chain k, .inl ⟨rfl, rfl, rfl⟩⟩
    · subst r3; exact ⟨ps3 k, ends3 k, hd3T.bank.chain k, .inr ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨xs, d, chainT, which⟩ := activeChain
  rcases publish q (ownerTree_seek p) pcT spanT nearT chainT tx7 with
    ⟨t1, legPub, ins, _, sz⟩ | ⟨t1, legFail, pcMiss, memFail, regsFail, _⟩
  · -- Success path: published into bucket and returned to `.back 1 0 pstep`
    let t2 := (Site.owner l).returned t1
    have legAll : Leg q u t2 1 2630 := legIns.trans legPub
    have rChild : ∃ cb : Bool, framePtr r = (Site.owner l).childFrame cb := by
      rcases (by omega : r = 2 ∨ r = 3) with e | e
      · refine ⟨true, ?_⟩; rw [e]; cases l <;> rfl
      · refine ⟨false, ?_⟩; rw [e]; cases l <;> rfl
    obtain ⟨cb, hcb⟩ := rChild
    have dRange : 0x104000 ≤ (alignToDword d).toNat ∧ (alignToDword d).toNat + 8 ≤ 0x800000 ∧
        (∀ x, (childLayout h).used a.c x → alignToDword d ≠ x + 16) ∧
        alignToDword d ≠ TopHash.slot u + 16 ∧ alignToDword d ≠ TopHash.slot u + 24 := by
      have caseD : d = head ((childLayout h).limit r) k ∨ ∃ w, RowUsed h a.c r w ∧ d = w + 28 := by
        rcases which with ⟨r2, _, rfl⟩ | ⟨r3, _, rfl⟩
        · subst r2
          rcases (hd2T.bank.chain k).end_cases with e | ⟨w, hw, e⟩
          · exact .inl e
          · exact .inr ⟨w, hd2T.bank.used k w hw, e⟩
        · subst r3
          rcases (hd3T.bank.chain k).end_cases with e | ⟨w, hw, e⟩
          · exact .inl e
          · exact .inr ⟨w, hd3T.bank.used k w hw, e⟩
      rcases caseD with rfl | ⟨w, hw, rfl⟩
      · have rm := (childLayout h).limit_room lo capR
        have hn := (childLayout h).head_nat lo capR k
        have al := alignToDword_toNat (head ((childLayout h).limit r) k)
        have gapS := (childLayout h).headGap lo capR k ⟨r, a.c r, lo, room, pos⟩
        have vs := same.valid
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · intro x hx eq
          have gapX := (childLayout h).headGap lo capR k ((childLayout h).used_sub x hx)
          have vx := (childLayout h).pool.entry x ((childLayout h).used_sub x hx)
          unfold Entry at vx
          have off16 : (16 : Word).toNat = 16 := rfl
          have e := congrArg BitVec.toNat eq
          rw [BitVec.toNat_add_of_lt (by omega)] at e
          omega
        · intro eq
          unfold Entry at vs
          have off16 : (16 : Word).toNat = 16 := rfl
          have e := congrArg BitVec.toNat eq
          rw [BitVec.toNat_add_of_lt (by omega)] at e
          omega
        · intro eq
          unfold Entry at vs
          have off24 : (24 : Word).toNat = 24 := rfl
          have e := congrArg BitVec.toNat eq
          rw [BitVec.toNat_add_of_lt (by omega)] at e
          omega
      · have wu := hw.used lo
        have vw := (childLayout h).pool.entry w ((childLayout h).used_sub w wu)
        have alw := LogHeads.Bucket.Site.ChildInsert.alignedTail vw
        have sepS := (childLayout h).margins lo room pos w wu
        have vs := same.valid
        unfold Entry at vw vs
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · intro x hx eq
          have vx := (childLayout h).pool.entry x ((childLayout h).used_sub x hx)
          unfold Entry at vx
          have off16 : (16 : Word).toNat = 16 := rfl
          have e := congrArg BitVec.toNat eq
          rw [alw, BitVec.toNat_add_of_lt (by omega)] at e
          rcases (childLayout h).pool.separate w ((childLayout h).used_sub w wu)
              x ((childLayout h).used_sub x hx) with rfl | h1 | h2 <;> omega
        · intro eq
          have off16 : (16 : Word).toNat = 16 := rfl
          have e := congrArg BitVec.toNat eq
          rw [alw, BitVec.toNat_add_of_lt (by omega)] at e
          omega
        · intro eq
          have off24 : (24 : Word).toNat = 24 := rfl
          have e := congrArg BitVec.toNat eq
          rw [alw, BitVec.toNat_add_of_lt (by omega)] at e
          omega
    have fnR := Lazy.frame_nat (j := r) (by omega)
    have t2Mem : ∀ x : Word, x ≠ alignToDword d → x ≠ framePtr r → t2.getMem x = t.getMem x := by
      intro x xd xf
      have alFrame : alignToDword (t1.getReg .x4 + 4) = framePtr r := by
        rw [ins.regs .x4 (by decide), tx4]
        apply BitVec.eq_of_toNat_eq
        have off4 : (4 : Word).toNat = 4 := rfl
        rw [alignToDword_toNat, BitVec.toNat_add_of_lt (by omega), fnR]
        omega
      change ((t1.setReg .x16 (t1.getReg .x8 + 32)).setWord32 (t1.getReg .x4 + 4)
        ((t1.getReg .x8 + 32).truncate 32)).getMem x = t.getMem x
      have s1 : ((t1.setReg .x16 (t1.getReg .x8 + 32)).setWord32 (t1.getReg .x4 + 4)
          ((t1.getReg .x8 + 32).truncate 32)).getMem x = t1.getMem x :=
        MachineState.getMem_setMem_ne (fun e => xf (e.trans alFrame))
      rw [s1, MachineState.getMem, ins.mem]
      exact MachineState.getMem_setMem_ne xd
    have t2MemFromT1 : ∀ x : Word, x ≠ framePtr r → t2.getMem x = t1.getMem x := by
      intro x xf
      have alFrame : alignToDword (t1.getReg .x4 + 4) = framePtr r := by
        rw [ins.regs .x4 (by decide), tx4]
        apply BitVec.eq_of_toNat_eq
        have off4 : (4 : Word).toNat = 4 := rfl
        rw [alignToDword_toNat, BitVec.toNat_add_of_lt (by omega), fnR]
        omega
      change ((t1.setReg .x16 (t1.getReg .x8 + 32)).setWord32 (t1.getReg .x4 + 4)
        ((t1.getReg .x8 + 32).truncate 32)).getMem x = t1.getMem x
      exact MachineState.getMem_setMem_ne (fun e => xf (e.trans alFrame))
    have memOut : ∀ x : Word, x.toNat < 0x1928 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨
        0x800000 ≤ x.toNat ∨ x = 0x100000 → t2.getMem x = u.getMem x := by
      intro x hx
      have vs := same.valid
      have x0 : x.toNat < 0x1928 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨
          0x800000 ≤ x.toNat ∨ x.toNat = 0x100000 := by
        rcases hx with h1 | h2 | h3 | rfl
        · exact .inl h1
        · exact .inr (.inl h2)
        · exact .inr (.inr (.inl h3))
        · right; right; right; rfl
      rw [t2Mem x
        (fun e => by rw [e] at x0; omega)
        (fun e => by rw [e, fnR] at x0; omega)]
      exact same.mem x (by omega) (by unfold Entry at vs; omega)
    obtain ⟨ret', cnt', pad'⟩ := ret.move memOut
    -- Heads at t1, then move to t2
    have newRowUsed : RowUsed h (a.bump r).c r (TopHash.slot u) :=
      ⟨a.c r, by simp [Account.bump], room, pos⟩
    have headsAtT2 :
        (∃ ps' ends', Heads t2 (head ((childLayout h).limit 2)) (RowUsed h (a.bump r).c 2) ps' ends') ∧
        (∃ ps' ends', Heads t2 (head ((childLayout h).limit 3)) (RowUsed h (a.bump r).c 3) ps' ends') := by
      have moveT1T2 : ∀ (k0 : Nat) (ps' : Fin 128 → List Word) (ends' : Fin 128 → Word),
          2 ≤ k0 → k0 ≤ 3 →
          Heads t1 (head ((childLayout h).limit k0)) (RowUsed h (a.bump r).c k0) ps' ends' →
          Heads t2 (head ((childLayout h).limit k0)) (RowUsed h (a.bump r).c k0) ps' ends' := by
        intro k0 ps' ends' klo khi hdt1
        have capK : (childLayout h).cap k0 = 12250 := by
          rcases (by omega : k0 = 2 ∨ k0 = 3) with rfl | rfl <;> [exact rc.1; exact rc.2]
        have rmK := (childLayout h).limit_room klo capK
        refine hdt1.move ?_ ?_
        · intro m
          unfold LogHeads.Append.pointer
          rw [WordMem.getWord32_eq, WordMem.getWord32_eq]
          apply t2MemFromT1
          intro eq
          have hn := (childLayout h).head_nat klo capK m
          have al := alignToDword_toNat (head ((childLayout h).limit k0) m)
          have e := congrArg BitVec.toNat eq
          rw [fnR] at e
          omega
        · intro x hx
          obtain ⟨m, _, hcap, eq⟩ := hx
          have xr := (childLayout h).range klo hcap
          have al := LogHeads.Bucket.Site.ChildInsert.alignedTail (x := x) ⟨by omega, by omega, by omega⟩
          unfold LogHeads.Append.pointer
          rw [WordMem.getWord32_eq, WordMem.getWord32_eq]
          apply t2MemFromT1
          intro e0
          have e := congrArg BitVec.toNat e0
          rw [al, fnR] at e
          omega
      rcases which with ⟨r2, rfl, rfl⟩ | ⟨r3, rfl, rfl⟩
      · subst r2
        have pend : LogHeads.Append.Pending t (ends2 k) (t.getReg .x8) := by
          rw [x8]
          exact pending same.valid (apart2 k) (by rw [← x8]; exact tail0)
        have h2t1 : Heads t1 (head ((childLayout h).limit 2)) (RowUsed h (a.bump 2).c 2)
            (fun m => if m = k then ps2 k ++ [t.getReg .x8] else ps2 m)
            (fun m => if m = k then t.getReg .x8 + 28 else ends2 m) :=
          hd2T.publish pend (by rw [x8]; exact apart2) (fun _ hx => hx.mono_bump)
            (by rw [x8]; exact newRowUsed) sz ins.mem
        have apart23 : ∀ m : Fin 128, ends2 k ≠ ends3 m := by
          intro m eq
          rcases (hd2T.bank.chain k).end_cases with e2 | ⟨w2, hw2, e2⟩ <;>
          rcases (hd3T.bank.chain m).end_cases with e3 | ⟨w3, hw3, e3⟩
          · exact (childLayout h).heads_apart rc.1 rc.2 k m (e2.symm.trans (eq.trans e3))
          · have u3 := (hd3T.bank.used m w3 hw3).used (by decide)
            have g := (childLayout h).headGap le_rfl rc.1 k ((childLayout h).used_sub w3 u3)
            have vw := (childLayout h).pool.entry w3 ((childLayout h).used_sub w3 u3)
            have al := LogHeads.Bucket.Site.ChildInsert.alignedTail vw
            rw [e2, e3] at eq
            rw [eq, al] at g
            omega
          · have u2 := (hd2T.bank.used k w2 hw2).used le_rfl
            have g := (childLayout h).headGap (by decide) rc.2 m ((childLayout h).used_sub w2 u2)
            have vw := (childLayout h).pool.entry w2 ((childLayout h).used_sub w2 u2)
            have al := LogHeads.Bucket.Site.ChildInsert.alignedTail vw
            rw [e2, e3] at eq
            rw [← eq, al] at g
            omega
          · have u2 := hd2T.bank.used k w2 hw2
            have u3 := hd3T.bank.used m w3 hw3
            have sameW : w2 = w3 := add_right_cancel (e2.symm.trans (eq.trans e3))
            subst sameW
            obtain ⟨m2, _, h2, eq2⟩ := u2
            obtain ⟨m3, _, h3, eq3⟩ := u3
            have sep := (childLayout h).ordered le_rfl (by decide : 2 < 3)
            unfold Layout.slot at eq2 eq3
            omega
        obtain ⟨v2, z2⟩ := (hd2T.bank.chain k).terminal
        have h3t1 : Heads t1 (head ((childLayout h).limit 3)) (RowUsed h (a.bump 2).c 3) ps3 ends3 := by
          rw [RowUsed.eq_bump_ne 3 2 (by decide)]
          exact hd3T.peer v2 z2 apart23 ins.mem
        exact ⟨⟨_, _, moveT1T2 2 _ _ le_rfl (by decide) h2t1⟩,
               ⟨_, _, moveT1T2 3 _ _ (by decide) le_rfl h3t1⟩⟩
      · subst r3
        have pend : LogHeads.Append.Pending t (ends3 k) (t.getReg .x8) := by
          rw [x8]
          exact pending same.valid (apart3 k) (by rw [← x8]; exact tail0)
        have h3t1 : Heads t1 (head ((childLayout h).limit 3)) (RowUsed h (a.bump 3).c 3)
            (fun m => if m = k then ps3 k ++ [t.getReg .x8] else ps3 m)
            (fun m => if m = k then t.getReg .x8 + 28 else ends3 m) :=
          hd3T.publish pend (by rw [x8]; exact apart3) (fun _ hx => hx.mono_bump)
            (by rw [x8]; exact newRowUsed) sz ins.mem
        have apart32 : ∀ m : Fin 128, ends3 k ≠ ends2 m := by
          intro m eq
          rcases (hd3T.bank.chain k).end_cases with e3 | ⟨w3, hw3, e3⟩ <;>
          rcases (hd2T.bank.chain m).end_cases with e2 | ⟨w2, hw2, e2⟩
          · exact (childLayout h).heads_apart rc.1 rc.2 m k (e2.symm.trans (eq.symm.trans e3))
          · have u2 := (hd2T.bank.used m w2 hw2).used le_rfl
            have g := (childLayout h).headGap (by decide) rc.2 k ((childLayout h).used_sub w2 u2)
            have vw := (childLayout h).pool.entry w2 ((childLayout h).used_sub w2 u2)
            have al := LogHeads.Bucket.Site.ChildInsert.alignedTail vw
            rw [e3, e2] at eq
            rw [eq, al] at g
            omega
          · have u3 := (hd3T.bank.used k w3 hw3).used (by decide)
            have g := (childLayout h).headGap le_rfl rc.1 m ((childLayout h).used_sub w3 u3)
            have vw := (childLayout h).pool.entry w3 ((childLayout h).used_sub w3 u3)
            have al := LogHeads.Bucket.Site.ChildInsert.alignedTail vw
            rw [e3, e2] at eq
            rw [← eq, al] at g
            omega
          · have u3 := hd3T.bank.used k w3 hw3
            have u2 := hd2T.bank.used m w2 hw2
            have sameW : w3 = w2 := add_right_cancel (e3.symm.trans (eq.trans e2))
            subst sameW
            obtain ⟨m3, _, h3, eq3⟩ := u3
            obtain ⟨m2, _, h2, eq2⟩ := u2
            have sep := (childLayout h).ordered le_rfl (by decide : 2 < 3)
            unfold Layout.slot at eq2 eq3
            omega
        obtain ⟨v3, z3⟩ := (hd3T.bank.chain k).terminal
        have h2t1 : Heads t1 (head ((childLayout h).limit 2)) (RowUsed h (a.bump 3).c 2) ps2 ends2 := by
          rw [RowUsed.eq_bump_ne 2 3 (by decide)]
          exact hd2T.peer v3 z3 apart32 ins.mem
        exact ⟨⟨_, _, moveT1T2 2 _ _ le_rfl (by decide) h2t1⟩,
               ⟨_, _, moveT1T2 3 _ _ (by decide) le_rfl h3t1⟩⟩
    -- CacheOK and Frozen at t2
    have silentT2 : LogHeads.Bucket.Site.ChildInsert.Silent t t2 := by
      apply LogHeads.Bucket.Site.ChildInsert.Silent.outside
      intro x xlo xhi
      exact t2Mem x (fun e => by rw [e] at xhi; omega) (fun e => by rw [e, fnR] at xhi; omega)
    have ct2 : CacheOK q t₀ t2 := silentT2.cache ct'
    have ft2 : Frozen t₀ t2 := by
      intro x hx
      refine (t2Mem x ?_ ?_).trans (ft' x hx)
      · intro e; rw [e] at hx; omega
      · intro e; rw [e, fnR] at hx; omega
    -- Slots and Store at t2
    have slots2 : Slots (AtDepth (childLayout h) (Layout.bump a.c r) (remaining h)) t2 := by
      refine slots'.move silentT2.keep ?_
      intro d0 x hx
      have usedX := ((childLayout h).used_step lo room pos x).mp hx.used
      apply t2Mem (x + 16)
      · intro eq
        rcases usedX with old | rfl
        · exact dRange.2.2.1 x old eq.symm
        · exact dRange.2.2.2.1 eq.symm
      · intro eq
        have vx := (childLayout h).pool.entry x ((childLayout h).used_sub x hx.used)
        unfold Entry at vx
        have off16 : (16 : Word).toNat = 16 := rfl
        have e := congrArg BitVec.toNat eq
        rw [BitVec.toNat_add_of_lt (by omega), fnR] at e
        omega
    have upd2 : Heap.Update u t2 r 1 := by
      have alR : (framePtr r).toNat % 8 = 0 := by rw [fnR]; omega
      have rx4 : t1.getReg .x4 = framePtr r := (ins.regs .x4 (by decide)).trans tx4
      have rx8 : t1.getReg .x8 = TopHash.slot u := (ins.regs .x8 (by decide)).trans x8
      have t1Frame : t1.getMem (framePtr r) = u.getMem (framePtr r) := by
        have eq1 : t1.getMem (framePtr r) = t.getMem (framePtr r) := by
          rw [MachineState.getMem, ins.mem]
          exact MachineState.getMem_setMem_ne (fun e => by rw [← e, fnR] at dRange; omega)
        exact eq1.trans (same.frames (framePtr r) (by omega) (by omega))
      refine ⟨by omega, ?_, ?_, ?_⟩
      · have w0 : TopSeek.first t2 (framePtr r) = (t2.getWord32 (framePtr r + BitVec.ofNat 64 0)).zeroExtend 64 := by
          rw [TopSeek.first, TopSeek.word_eq_getWord32 alR t2 0]
        have w0u : TopSeek.first u (framePtr r) = (u.getWord32 (framePtr r + BitVec.ofNat 64 0)).zeroExtend 64 := by
          rw [TopSeek.first, TopSeek.word_eq_getWord32 alR u 0]
        rw [w0, w0u, show (BitVec.ofNat 64 0 : Word) = 0 from rfl, BitVec.add_zero]
        have off4 : (4 : Word).toNat = 4 := rfl
        have al4 : (framePtr r + 4).toNat % 4 = 0 := by
          rw [BitVec.toNat_add_of_lt (by omega), fnR]; omega
        have al0 : (framePtr r).toNat % 4 = 0 := by rw [fnR]; omega
        have ne4 : framePtr r + 4 ≠ framePtr r := by
          intro eq
          have e := congrArg BitVec.toNat eq
          rw [BitVec.toNat_add_of_lt (by omega), fnR] at e
          omega
        change (((t1.setReg .x16 (t1.getReg .x8 + 32)).setWord32 (t1.getReg .x4 + 4)
          ((t1.getReg .x8 + 32).truncate 32)).getWord32 (framePtr r)).zeroExtend 64 = _
        rw [rx4, WordMem.getWord32_setWord32_ne _ _ _ _ al4 al0 ne4]
        change (t1.getWord32 (framePtr r)).zeroExtend 64 = (u.getWord32 (framePtr r)).zeroExtend 64
        rw [WordMem.getWord32_eq, WordMem.getWord32_eq,
          show alignToDword (framePtr r) = framePtr r by
            apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, fnR]; omega,
          t1Frame]
      · have vs := same.valid
        unfold Entry at vs
        have off32 : (32 : Word).toNat = 32 := rfl
        have endU : Heap.endAt u r = (TopHash.slot u).toNat := by
          rw [Heap.endAt, ← Heap.slot_eq ptr]
        rw [Heap.endAt, endU, TopSeek.word_eq_getWord32 alR t2 4]
        change (((t1.setReg .x16 (t1.getReg .x8 + 32)).setWord32 (t1.getReg .x4 + 4)
          ((t1.getReg .x8 + 32).truncate 32)).getWord32 (framePtr r + 4)).zeroExtend 64 |>.toNat = _
        rw [rx4, WordMem.getWord32_setWord32_same, rx8, BitVec.zeroExtend,
          BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_add_of_lt (by omega)]
        omega
      · intro x xlo xhi xne _
        rw [t2Mem x (fun e => by rw [e] at xhi; omega) xne]
        exact same.frames x xlo xhi
    have store2 : Store h t2 (a.bump r).c := by
      simpa only [bump_eq] using phys.store.save lo high room upd2 slots2
    have phys' : Physical h q t₀ (a.bump r) t2 :=
      ⟨valid', store2, headsAtT2.1, headsAtT2.2, ct2, ft2⟩
    -- TreeRegs at t2
    have regs' : TreeRegs t2 := by
      have rkeep (reg : Reg) (hr : reg ≠ .x16)
          (h1 : reg ∉ [.x1, .x9, .x16, .x17, .x18, .x19]) :
          t2.getReg reg = t.getReg reg := by
        unfold t2 LogHeads.Bucket.Site.returned
        rw [MachineState.getReg_setPC, MachineState.setWord32, MachineState.getReg_setMem,
          MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
        exact ins.regs reg h1
      have m2008 : t2.getMem 0x2008 = t.getMem 0x2008 :=
        t2Mem 0x2008 (fun e => by rw [e] at dRange; omega) (fun e => by rw [e, fnR] at *; omega)
      have m100008 : t2.getMem 0x100008 = t.getMem 0x100008 :=
        t2Mem 0x100008 (fun e => by rw [e] at dRange; omega) (fun e => by rw [e, fnR] at *; omega)
      have m4320 : t2.getMem 4320 = t.getMem 4320 :=
        t2Mem 4320 (fun e => by rw [e] at dRange; omega) (fun e => by rw [e, fnR] at *; omega)
      refine ⟨⟨(rkeep .x2 (by decide) (by decide)).trans rt'.stack,
        (rkeep .x27 (by decide) (by decide)).trans rt'.radix,
        (rkeep .x5 (by decide) (by decide)).trans rt'.hash,
        (rkeep .x10 (by decide) (by decide)).trans rt'.src,
        (rkeep .x11 (by decide) (by decide)).trans rt'.len,
        (rkeep .x12 (by decide) (by decide)).trans rt'.dst,
        m2008.trans (rt'.packet.trans m4320.symm),
        m100008.trans (rt'.ctrl.trans m4320.symm)⟩,
        (rkeep .x3 (by decide) (by decide)).trans tx3,
        (rkeep .x6 (by decide) (by decide)).trans tx6,
        (rkeep .x7 (by decide) (by decide)).trans tx7⟩
    -- At h l (a.bump r) t2 (.back 1 0 pstep)
    have keepFrame (x : Nat) (xhi : x < h.count) :
        t2.getMem (framePtr x + 24) = u.getMem (framePtr x + 24) := by
      have xlt : x < 128 := by omega
      have fnX := Lazy.frame_nat xlt
      have off24 : (24 : Word).toNat = 24 := rfl
      rw [t2Mem (framePtr x + 24)
        (fun e => by
          have := congrArg BitVec.toNat e
          rw [BitVec.toNat_add_of_lt (by omega)] at this
          omega)
        (fun e => by
          have := congrArg BitVec.toNat e
          rw [BitVec.toNat_add_of_lt (by omega), fnX, fnR] at this
          omega)]
      exact same.frames (framePtr x + 24)
        (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
        (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
    have oth'' : Others h (a.bump r) t2 1 := by
      intro x xlo xhi _
      by_cases xr : x = r
      · subst x
        refine restR.move (keepFrame r hi) (fun y hy => ?_) rfl
        simp only [Account.bump]
        have ne : y ≠ r := by omega
        rw [if_neg ne]
      · refine (oth x xlo xhi xr).move (keepFrame x xhi) (fun y hy => ?_) rfl
        simp only [Account.bump]
        have ne : y ≠ r := by omega
        rw [if_neg ne]
    have pc2 : t2.pc = TopSeek.loc l.seek 18 := rfl
    have ptr2 : t2.getReg .x4 = framePtr (supplier 1 pstep) := by
      unfold t2 LogHeads.Bucket.Site.returned
      rw [MachineState.getReg_setPC, MachineState.setWord32, MachineState.getReg_setMem,
        MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      exact (ins.regs .x4 (by decide)).trans (tx4.trans (by rw [rEq]))
    have ctrl2 : Control t2 1 pstep 0 := wait.ctrl.move (keepFrame 1 wait.inner.2)
    have len2 : Lengths (a.bump r) 1 pstep 1 := by rw [rEq]; exact wait.len.bump
    have rootTag : ∃ m : Fin 128, LogHeads.Append.pointer t2
        (BitVec.ofNat 64 ((childLayout h).slot (supplier 1 pstep) (pstep / 2)) + 24) =
        BitVec.ofNat 64 m.val := by
      refine ⟨k, ?_⟩
      have slotEq : BitVec.ofNat 64 ((childLayout h).slot (supplier 1 pstep) (pstep / 2)) =
          TopHash.slot u := by
        apply BitVec.eq_of_toNat_eq
        have vs := same.valid
        unfold Entry at vs
        rw [← rEq, ← wait.len.draw, ← rEq]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), pos]
      rw [slotEq]
      have al24 : alignToDword (TopHash.slot u + 24) = TopHash.slot u + 24 := by
        have vs := same.valid
        unfold Entry at vs
        have off24 : (24 : Word).toNat = 24 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [alignToDword_toNat, BitVec.toNat_add_of_lt (by omega)]
        omega
      unfold LogHeads.Append.pointer
      rw [WordMem.getWord32_eq, al24, t2Mem (TopHash.slot u + 24)
        (fun e => dRange.2.2.2.2 e.symm)
        (fun e => by
          have vs := same.valid
          unfold Entry at vs
          have off24 : (24 : Word).toNat = 24 := rfl
          have e' := congrArg BitVec.toNat e
          rw [BitVec.toNat_add_of_lt (by omega), fnR] at e'
          omega)]
      rw [← al24, ← WordMem.getWord32_eq]
      exact tagT.1
    have atT : At h l (ownerTop p) (a.bump r) t2 (.back 1 0 pstep) :=
      ⟨.root, oth'', pc2, ptr2, le_rfl, wait.inner.2, ctrl2, len2,
        fun h2 => absurd h2 (by decide), fun _ => rootTag⟩
    have usg := usage_bump_internal (a := a) (s := u) (t := t2) lo hi
    have ub := usage_bounds (s := t2) valid'
    have h4 : 4 ≤ H := by
      have := supported h
      rcases this with e | e | e <;> omega
    have pay := spend_pair ok (y := usage h (a.bump r) t2) (r' := reserve H 0 .rootBack)
      (n := 2630) usg.1 ub.1 usg.2.1 (by simp only [usage, cnt'])
      (by
        have hcnt : (usage h (a.bump r) t2).cnt = (usage h a u).cnt := by simp only [usage, cnt']
        have hpad : (usage h (a.bump r) t2).pad = (usage h a u).pad := by simp only [usage, pad']
        have htw := usg.2.2.2.1
        rw [if_neg (by omega : ¬ 4 ≤ r)] at htw
        have hidx := usg.2.2.2.2
        rw [if_pos root] at hidx
        unfold phi reserve at *
        omega)
    have blk : (1 : Nat) = (Ticket.pair.fee 2630).blocks := by decide
    refine edge_of_leg (tag := .pair) legAll pay
      (by unfold Budget.fuel Budget.blocks Ticket.fee; omega) blk ?_
    exact ⟨a.bump r, .back 1 0 pstep, phys', ret', regs', atT, ok_least H _ _⟩
  · -- Failure path: bucket refused, return miss via `miss` + `Miss.returned`
    have pc55 : t1.pc = l.pc 55 := pcMiss.trans (owner_miss_eq p)
    have ctrl1 : t1.getReg .x3 = 0x100000 := (regsFail .x3 (by decide)).trans tx3
    have stack1 : t1.getReg .x2 = 0x18d0 := (regsFail .x2 (by decide)).trans tx2
    have ra1 : t1.getMem 0x100000 = l.link := by
      rw [MachineState.getMem, memFail]
      exact (same.frames 0x100000 (by decide) (by decide)).trans ret.link
    obtain ⟨t2, runMiss, outMiss⟩ := miss pc55 ctrl1 ra1
    have legAll : Leg q u t2 1 2630 := (legIns.trans legFail).trans (Leg.steps q runMiss)
    have retry1 : Retry z tree q mark fs i j p t1 := by
      apply ret.retry.move
      intro x hx
      have pr := saved_protected hx
      unfold Protected at pr
      have vs := same.valid
      unfold Entry at vs
      rw [MachineState.getMem, memFail]
      exact same.mem x (by omega) (by omega)
    have retExit : Returned z tree q mark fs i j p t2 :=
      outMiss.returned retry1 (ownerTree_link p) stack1
    have pay : Spend b (Ticket.pair.fee 2630) ⟨0, 0, 0, 0⟩ := by
      obtain ⟨hp, hm, ho, hw⟩ := ok
      have hidx := usgU.2.2.2.2
      rw [if_pos root] at hidx
      have hint := usgU.1
      unfold phi reserve at hw
      constructor <;> simp only [Ticket.fee] <;> omega
    refine Edge.step .pair 2630 ⟨0, 0, 0, 0⟩ pay
      (by unfold Budget.fuel Budget.blocks Ticket.fee; omega) ?_
    exact legAll.path.imp (fun _ eq => .inl (eq ▸ retExit))

#print axioms edge_pair_deep
#print axioms edge_pair_indexed
end Alias29.U2752.LogCap.OwnerWalk
