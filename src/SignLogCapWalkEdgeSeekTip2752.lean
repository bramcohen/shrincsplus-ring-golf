import SignLogCapWalkLive2752
import SignLogCapWalkFull2752
import SignLogCapWalkRow2752
import SignLogCapWalkMove2752
import SignLogCapWalkExit2752
import SignLogCapWalkLeafSave2752
import SignLogCapWalkHeadKeep2752

/-! Owner-walk edge rules for the seek and tip cuts (CERT.8.2.4.1).

* `edge_seek`: dispatches a non-root seek cut via `Store.dispatch` (full row
  returns a miss via `Miss.returned` + `terminal`; tip row steps to `.tip`;
  internal row descends via `Parent.descendPaid` to `.seek` or resumes a
  pending scan via `Row.pendingPaid` to `.scan`).
* `edge_tip`: serves a tip row via `Store.leaf`, bumping the ghost account and
  returning to the waiting parent cut `.back`.

Hypotheses:
* `edge_seek`: none beyond the live predicate of `.seek r depth`.
* `edge_tip`: takes two fixed entry-state premises on `t₀` not carried in `LiveAt`
  (both constant across the walk and supplied at walk entry):
  - `tab : Signer.Scan.Stores.Menu.Table t₀`
  - `degree : ∀ k < 2, Signer.MenuMiss.degree t₀ k ≤ 7` -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout remaining physicalEntry frameNumber)
open Signer.Scan.Stores.OwnerOffer (count)
open Signer.Scan.Attached.Route (height)
open LogHeads.Bucket.Site (ChildReady head)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Layout slotsF tipsL testsQ probesT)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Retry Returned)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {z tree t₀ s t u : MachineState} {q : Hash} {mark : Mark}
  {fs : History Place} {i j r depth : Nat} {p : Place} {h : Height}
  {a : Account} {b : Budget}

theorem height_count_pow (h : Height) : h.count = 2 ^ h.value.toNat := by
  cases h <;> decide

theorem ownerTree_siteHeight (p : Place) :
    Lazy.siteHeight (ownerTree p) = height p := by
  rw [ownerTree_eq]
  cases height p <;> rfl

theorem bump_eq (a : Account) (r : Nat) :
    Layout.bump a.c r = (a.bump r).c := by
  funext x
  simp only [Layout.bump, Account.bump]
  split <;> simp

theorem Account.valid_bump (valid : Account.Valid h a) (lo : 2 ≤ r) (hi : r < 2*h.count)
    (room : a.c r < (childLayout h).cap r) : Account.Valid h (a.bump r) := by
  refine ⟨fun x xlo xhi => ?_, valid.swept⟩
  simp only [Account.bump]
  split
  next eq => subst eq; omega
  next => exact valid.cap x xlo xhi

theorem RowUsed.eq_bump_ne (k r : Nat) (ne : k ≠ r) :
    RowUsed h (a.bump r).c k = RowUsed h a.c k := by
  funext x
  simp only [RowUsed, Account.bump, if_neg ne]

theorem RowUsed.mono_bump {k : Nat} {x : Word} (hx : RowUsed h a.c k x) :
    RowUsed h (a.bump r).c k x := by
  obtain ⟨m, hm, hcap, eq⟩ := hx
  refine ⟨m, ?_, hcap, eq⟩
  simp only [Account.bump]
  split <;> omega

theorem RowUsed.used {k : Nat} {x : Word} (lo : 2 ≤ k) (hx : RowUsed h a.c k x) :
    (childLayout h).used a.c x := by
  obtain ⟨m, hm, hcap, eq⟩ := hx
  exact ⟨k, m, lo, hm, hcap, eq⟩

theorem Retained.move (ret : Retained z tree q mark fs i j p t₀ s)
    (kept : ∀ x : Word, x.toNat < 0x1928 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨
      0x800000 ≤ x.toNat ∨ x = 0x100000 → t.getMem x = s.getMem x) :
    Retained z tree q mark fs i j p t₀ t ∧ count t = count s ∧ pad t = pad s := by
  have retry' : Retry z tree q mark fs i j p t := by
    apply ret.retry.move
    intro x hx
    have pr := saved_protected hx
    unfold Protected at pr
    apply kept
    omega
  have header' : Signer.Scan.PathWire.Header t := by
    refine ret.header.move (ret.header.table.transfer (fun x lo _ => kept x (by omega))) ?_
    intro x hx
    apply kept
    rcases hx with rfl | rfl <;> decide
  have offers' : Signer.OfferZero.Table t := by
    intro k hk m hm
    have addr := Signer.OfferZero.ptr_nat hk hm
    rw [kept _ (by omega)]
    exact ret.offers k hk m hm
  have cnt : count t = count s := by
    unfold count
    rw [WordMem.getWord32_eq, WordMem.getWord32_eq, kept _ (by decide)]
  have pd : pad t = pad s := by
    unfold pad
    rw [kept _ (by decide)]
  refine ⟨⟨retry', (kept _ (by decide)).trans ret.link, header', ?_,
    (kept _ (by decide)).trans ret.path, offers', (kept _ (by decide)).trans ret.pos, ?_⟩,
    cnt, pd⟩
  · obtain ⟨n, hn⟩ := ret.row
    exact ⟨n, (kept _ (by decide)).trans hn⟩
  · rw [pd]; exact ret.padLt

theorem Retained.move_mem (ret : Retained z tree q mark fs i j p t₀ s) (mem : t.mem = s.mem) :
    Retained z tree q mark fs i j p t₀ t ∧ count t = count s ∧ pad t = pad s :=
  ret.move (fun x _ => by unfold MachineState.getMem; rw [mem])

theorem TreeRegs.of_kept (regs : TreeRegs s) (keep : TopSeek.Kept s t) : TreeRegs t := by
  refine ⟨⟨(keep.regs .x2 (by decide)).trans regs.ready.stack,
    (keep.regs .x27 (by decide)).trans regs.ready.radix,
    (keep.regs .x5 (by decide)).trans regs.ready.hash,
    (keep.regs .x10 (by decide)).trans regs.ready.src,
    (keep.regs .x11 (by decide)).trans regs.ready.len,
    (keep.regs .x12 (by decide)).trans regs.ready.dst,
    by rw [MachineState.getMem, MachineState.getMem, keep.mem]; exact regs.ready.packet,
    by rw [MachineState.getMem, MachineState.getMem, keep.mem]; exact regs.ready.ctrl⟩,
    (keep.regs .x3 (by decide)).trans regs.ctrl,
    (keep.regs .x6 (by decide)).trans regs.root,
    (keep.regs .x7 (by decide)).trans regs.mode⟩

theorem Stack.pop_info (stk : Stack h a u r (depth+1)) :
    ∃ pr pstep, r = supplier pr pstep ∧ Stack h a u pr depth ∧ Waiting h a u pr pstep ∧
      2 ≤ r ∧ r < 2*h.count := by
  cases stk with
  | @push pr _ pstep stk' wait =>
    have hi := wait.inner
    exact ⟨pr, pstep, rfl, stk', wait, by unfold supplier; omega, by unfold supplier; omega⟩

theorem edge_of_leg {done : MachineState → Prop} {live : Live} {tag : Ticket}
    {blocks work : Nat} {b' : Budget}
    (leg : Leg q u t blocks work) (pay : Spend b (tag.fee work) b')
    (pos : 0 < (tag.fee work).fuel) (hb : blocks = (tag.fee work).blocks)
    (next : live b' t) : Edge q done live b u := by
  refine Edge.step tag work b' pay pos ?_
  rw [← hb]
  exact leg.path.imp (fun _ eq => .inr (eq ▸ next))

theorem heads_keep_above {k : Nat} {ps : Fin 128 → List Word} {ends : Fin 128 → Word}
    (hd : Heads u (head ((childLayout h).limit k)) (RowUsed h a.c k) ps ends)
    (klo : 2 ≤ k) (khi : k ≤ 3) (rlo : 4 ≤ r)
    (mem : ∀ z : Word, 0x104000 ≤ z.toNat → z.toNat < (childLayout h).base r →
      t.getMem z = u.getMem z) :
    Heads t (head ((childLayout h).limit k)) (RowUsed h (a.bump r).c k) ps ends := by
  have cap : (childLayout h).cap k = 12250 := by
    have rc := root_caps h
    rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> [exact rc.1; exact rc.2]
  have ord := (childLayout h).ordered klo (by omega : k < r)
  have room := (childLayout h).limit_room klo cap
  rw [RowUsed.eq_bump_ne k r (by omega)]
  refine hd.move ?_ ?_
  · intro m
    unfold LogHeads.Append.pointer
    rw [WordMem.getWord32_eq, WordMem.getWord32_eq]
    have hnat := (childLayout h).head_nat klo cap m
    have al := alignToDword_toNat (head ((childLayout h).limit k) m)
    apply mem <;> omega
  · intro x hx
    obtain ⟨m, _, hcap, eq⟩ := hx
    have xr := (childLayout h).range klo hcap
    have al := LogHeads.Bucket.Site.ChildInsert.alignedTail (x := x) ⟨by omega, by omega, by omega⟩
    unfold LogHeads.Append.pointer
    rw [WordMem.getWord32_eq, WordMem.getWord32_eq]
    unfold Layout.slot at eq
    apply mem <;> omega

private theorem build_parent (phys : Physical h q t₀ a u) (regs : TreeRegs u)
    (lo : 2 ≤ r) (hi : r < h.count) (step : Nat)
    (ctrl : TopSeek.word u (framePtr r) 24 = BitVec.ofNat 64 step)
    (small : step < 2^64) : Lazy.Parent u r step := by
  have w := (Heap.width h).2
  refine ⟨by omega, by omega, regs.root, regs.mode,
    (phys.store.placed.cells r (by omega) (by omega)).inner hi, ?_⟩
  rw [ctrl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem build_records (phys : Physical h q t₀ a u)
    (k n : Nat) (lo : 2 ≤ k) (hi : k < 2*h.count) (eq : a.c k = n) :
    Lazy.Records u k n := by
  have cell := phys.store.placed.cells k (by omega) hi
  have win := phys.store.placed.window lo hi
  have low := cell.low
  have al := cell.align
  have high := cell.high
  have base := phys.store.placed.bases k lo hi
  rw [base] at low al
  have first : (TopSeek.first u (framePtr k)).toNat = (childLayout h).base k := by
    have := base
    unfold Heap.beginAt at this
    exact this
  refine ⟨by omega, by omega, ?_, by omega⟩
  rw [first, win.endEq, eq]
  unfold Layout.slot
  omega

/-- Edge rule for the `.down r depth step` cut (CERT.8.2.DOWN). -/
theorem edge_down {step : Nat}
    (phys : Physical (height p) q t₀ a u)
    (ret : Retained z tree q mark fs i j p t₀ u)
    (regs : TreeRegs u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.down r depth step))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat (depth+1) .down) b) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  set h := height p
  set H := h.value.toNat
  set l := ownerTree p
  obtain ⟨stk, allRows, pc, ptr, lo, inner, room, idle⟩ := cut
  have hi : r < 2*h.count := by omega
  have openRoom : Lazy.openAt u r := by
    right
    have win := phys.store.placed.window lo hi
    rw [BitVec.ult, win.endEq, win.limitEq, decide_eq_true_eq]
    unfold Layout.slot
    omega
  have stepLt : step < 2^64 := by
    have ccap := phys.valid.cap (supplier r step) (by unfold supplier; omega)
      (by unfold supplier; omega)
    have sl := (childLayout h).bound (supplier r step + 1) (by unfold supplier; omega)
    rw [(childLayout h).step (supplier r step) (by unfold supplier; omega)] at sl
    have dr := idle.len.draw
    have hf : slotsF H < 2^30 := by
      have := supported h
      rcases this with e | e | e <;> rw [e] <;> decide
    omega
  have par := build_parent phys regs lo inner step idle.ctrl.step stepLt
  obtain ⟨t', run', pc', node', keep'⟩ := par.descendPaid (l := l) (by omega) pc ptr openRoom idle.ctrl.cur
  obtain ⟨st', rt', ft', ct'⟩ := phys.store.kept keep' regs.ready phys.frozen phys.cache
  obtain ⟨ret', cnt', pad'⟩ := ret.move_mem keep'.mem
  obtain ⟨ps2, ends2, hd2⟩ := phys.heads2
  obtain ⟨ps3, ends3, hd3⟩ := phys.heads3
  have phys' : Physical h q t₀ a t' :=
    ⟨phys.valid, st',
      ⟨ps2, ends2, hd2.move (fun _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])
        (fun _ _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])⟩,
      ⟨ps3, ends3, hd3.move (fun _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])
        (fun _ _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])⟩,
      ct', ft'⟩
  have stkT : Stack h a t' (supplier r step) (depth + 1 + 1) :=
    .push (stk.move (fun _ _ => by unfold MachineState.getMem; rw [keep'.mem]) (fun _ _ => rfl) (fun _ _ => rfl))
      ⟨⟨by omega, inner⟩, idle.ctrl.move (by unfold MachineState.getMem; rw [keep'.mem]),
        idle.len, fun _ => ⟨idle.swept, room⟩⟩
  have rowsT : AllRows h a t' := fun x xlo xhi =>
    (allRows x xlo xhi).move (by unfold MachineState.getMem; rw [keep'.mem]) (fun _ _ => rfl) rfl
  have dlt : depth + 1 < H := by
    have pw := stk.pow
    have hc := height_count_pow h
    have : 2 ^ (depth + 1) < 2 ^ H := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
  have usg : usage h a t' = usage h a u := by simp only [usage, cnt', pad']
  have pay := spend_plain ok (y := usage h a t') (r' := reserve H (depth + 1 + 1) .seek) (n := 18)
    (by rw [usg]) (by rw [usg]) (by rw [usg])
    (by rw [usg]; unfold phi reserve; omega)
  exact edge_of_leg (tag := .plain) (Leg.steps q run') pay
    (by unfold Budget.fuel Budget.blocks Ticket.fee; omega) rfl
    ⟨a, .seek (supplier r step) (depth + 1), phys', ret', regs.of_kept keep',
      ⟨stkT, rowsT, pc', node'⟩, ok_least H _ _⟩

#print axioms edge_down

theorem edge_seek
    (phys : Physical (height p) q t₀ a u)
    (ret : Retained z tree q mark fs i j p t₀ u)
    (regs : TreeRegs u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.seek r depth))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat (depth+1) .seek) b) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  set h := height p
  set H := h.value.toNat
  set l := ownerTree p
  obtain ⟨stk, allRows, pc, ptr⟩ := cut
  obtain ⟨pr, pstep, rEq, stk', wait, lo, hi⟩ := stk.pop_info
  rcases phys.store.dispatch lo hi pc ptr regs.root regs.ctrl ret.link with
    ⟨t, run, out⟩ | ⟨room, t, run, keep, node, next⟩
  · have ord : 8 ≤ b.ordinary := by
      have hw := ok.2.2.2
      unfold phi reserve at hw
      omega
    exact terminal run (by decide) ord (out.returned ret.retry (ownerTree_link p) regs.ready.stack)
  · by_cases htip : h.count ≤ r
    · have isTip : TopSeek.tip u = true := by
        rw [TopSeek.tip, TopSeek.field, ptr, (phys.store.placed.cells r (by omega) hi).leaf htip |>.1]
        rfl
      rw [if_pos isTip] at next
      obtain ⟨st', rt', ft', ct'⟩ := phys.store.kept keep regs.ready phys.frozen phys.cache
      obtain ⟨ret', cnt', pad'⟩ := ret.move_mem keep.mem
      obtain ⟨ps2, ends2, hd2⟩ := phys.heads2
      obtain ⟨ps3, ends3, hd3⟩ := phys.heads3
      have phys' : Physical h q t₀ a t :=
        ⟨phys.valid, st',
          ⟨ps2, ends2, hd2.move (fun _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep.mem])
            (fun _ _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep.mem])⟩,
          ⟨ps3, ends3, hd3.move (fun _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep.mem])
            (fun _ _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep.mem])⟩,
          ct', ft'⟩
      have stkT : Stack h a t r (depth+1) :=
        stk.move (fun _ _ => by unfold MachineState.getMem; rw [keep.mem]) (fun _ _ => rfl) (fun _ _ => rfl)
      have rowsT : AllRows h a t := fun x xlo xhi =>
        (allRows x xlo xhi).move (by unfold MachineState.getMem; rw [keep.mem]) (fun _ _ => rfl) rfl
      have usg : usage h a t = usage h a u := by simp only [usage, cnt', pad']
      have pay := spend_plain ok (y := usage h a t) (r' := reserve H (depth+1) .tip) (n := 6)
        (by rw [usg]) (by rw [usg]) (by rw [usg])
        (by rw [usg]; unfold phi reserve; omega)
      exact edge_of_leg (tag := .plain) (Leg.steps q run) pay
        (by unfold Budget.fuel Budget.blocks Ticket.fee; omega) rfl
        ⟨a, .tip r depth, phys', ret', regs.of_kept keep,
          ⟨stkT, rowsT, next, node, htip, hi, room⟩, ok_least H _ _⟩
    · have inner : r < h.count := by omega
      have openRoom : Lazy.openAt u r := by
        right
        have win := phys.store.placed.window lo hi
        rw [BitVec.ult, win.endEq, win.limitEq, decide_eq_true_eq]
        unfold Layout.slot
        omega
      rcases allRows r lo inner with ⟨step, idle⟩ | ⟨step, off, pos, scan⟩
      · have stepLt : step < 2^64 := by
          have ccap := phys.valid.cap (supplier r step) (by unfold supplier; omega)
            (by unfold supplier; omega)
          have sl := (childLayout h).bound (supplier r step + 1) (by unfold supplier; omega)
          rw [(childLayout h).step (supplier r step) (by unfold supplier; omega)] at sl
          have dr := idle.len.draw
          have hf : slotsF H < 2^30 := by
            have := supported h
            rcases this with e | e | e <;> rw [e] <;> decide
          omega
        have par := build_parent phys regs lo inner step idle.ctrl.step stepLt
        obtain ⟨t', run', pc', node', keep'⟩ := par.descendPaid (l := l) (by omega) pc ptr openRoom idle.ctrl.cur
        obtain ⟨st', rt', ft', ct'⟩ := phys.store.kept keep' regs.ready phys.frozen phys.cache
        obtain ⟨ret', cnt', pad'⟩ := ret.move_mem keep'.mem
        obtain ⟨ps2, ends2, hd2⟩ := phys.heads2
        obtain ⟨ps3, ends3, hd3⟩ := phys.heads3
        have phys' : Physical h q t₀ a t' :=
          ⟨phys.valid, st',
            ⟨ps2, ends2, hd2.move (fun _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])
              (fun _ _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])⟩,
            ⟨ps3, ends3, hd3.move (fun _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])
              (fun _ _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])⟩,
            ct', ft'⟩
        have stkT : Stack h a t' (supplier r step) (depth + 1 + 1) :=
          .push (stk.move (fun _ _ => by unfold MachineState.getMem; rw [keep'.mem]) (fun _ _ => rfl) (fun _ _ => rfl))
            ⟨⟨by omega, inner⟩, idle.ctrl.move (by unfold MachineState.getMem; rw [keep'.mem]),
              idle.len, fun _ => ⟨idle.swept, room⟩⟩
        have rowsT : AllRows h a t' := fun x xlo xhi =>
          (allRows x xlo xhi).move (by unfold MachineState.getMem; rw [keep'.mem]) (fun _ _ => rfl) rfl
        have dlt : depth + 1 < H := by
          have pw := stk.pow
          have hc := height_count_pow h
          have : 2 ^ (depth + 1) < 2 ^ H := by omega
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
        have usg : usage h a t' = usage h a u := by simp only [usage, cnt', pad']
        have pay := spend_plain ok (y := usage h a t') (r' := reserve H (depth + 1 + 1) .seek) (n := 18)
          (by rw [usg]) (by rw [usg]) (by rw [usg])
          (by rw [usg]; unfold phi reserve; omega)
        exact edge_of_leg (tag := .plain) (Leg.steps q run') pay
          (by unfold Budget.fuel Budget.blocks Ticket.fee; omega) rfl
          ⟨a, .seek (supplier r step) (depth + 1), phys', ret', regs.of_kept keep',
            ⟨stkT, rowsT, pc', node'⟩, ok_least H _ _⟩
      · have stepLt : step < 2^64 := by
          have ccap := phys.valid.cap (supplier r step) (by unfold supplier; omega)
            (by unfold supplier; omega)
          have sl := (childLayout h).bound (supplier r step + 1) (by unfold supplier; omega)
          rw [(childLayout h).step (supplier r step) (by unfold supplier; omega)] at sl
          have dr := scan.len.draw
          have hf : slotsF H < 2^30 := by
            have := supported h
            rcases this with e | e | e <;> rw [e] <;> decide
          omega
        have par := build_parent phys regs lo inner step scan.ctrl.step stepLt
        have inp : Lazy.Records u (Lazy.source r step) (step / 2 + 1) :=
          build_records phys (supplier r step) (step / 2 + 1) (by unfold supplier; omega)
            (by unfold supplier; omega) scan.len.draw
        have oth : Lazy.Records u (Lazy.peer r step) (Lazy.count step) :=
          build_records phys (peer r step) (width step) (by unfold peer; omega)
            (by unfold peer; omega) scan.len.other
        have row : Lazy.Row u r step off := ⟨par, inp, oth, scan.le⟩
        have saved : TopSeek.word u (framePtr r) 28 = Lazy.partner u r step off := by
          rw [scan.ctrl.cur]
          apply BitVec.eq_of_toNat_eq
          have pnat := oth.addr scan.le
          have base := phys.store.placed.bases (peer r step) (by unfold peer; omega) (by unfold peer; omega)
          unfold Heap.beginAt at base
          have hmem : (childLayout h).slot (peer r step) off < 2^64 := by
            have bound := oth.formed.trans oth.high
            unfold MEMORY_BYTES at bound
            unfold Layout.slot
            omega
          rw [partnerWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmem]
          change (childLayout h).slot (peer r step) off = (Lazy.record u (Lazy.peer r step) off).toNat
          rw [pnat]
          change (childLayout h).base (peer r step) + 32 * off = (TopSeek.first u (framePtr (peer r step))).toNat + 32 * off
          rw [base]
        obtain ⟨t', run', atRow⟩ := row.pendingPaid (l := l) (by omega) pc ptr openRoom saved
        have keep' : TopSeek.Kept u t' := atRow.toKept
        obtain ⟨st', rt', ft', ct'⟩ := phys.store.kept keep' regs.ready phys.frozen phys.cache
        obtain ⟨ret', cnt', pad'⟩ := ret.move_mem keep'.mem
        obtain ⟨ps2, ends2, hd2⟩ := phys.heads2
        obtain ⟨ps3, ends3, hd3⟩ := phys.heads3
        have phys' : Physical h q t₀ a t' :=
          ⟨phys.valid, st',
            ⟨ps2, ends2, hd2.move (fun _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])
              (fun _ _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])⟩,
            ⟨ps3, ends3, hd3.move (fun _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])
              (fun _ _ => by unfold LogHeads.Append.pointer; rw [WordMem.getWord32_eq, WordMem.getWord32_eq, MachineState.getMem, MachineState.getMem, keep'.mem])⟩,
            ct', ft'⟩
        have stkT : Stack h a t' r (depth+1) :=
          stk.move (fun _ _ => by unfold MachineState.getMem; rw [keep'.mem]) (fun _ _ => rfl) (fun _ _ => rfl)
        have othT : Others h a t' r := fun x xlo xhi _ =>
          (allRows x xlo xhi).move (by unfold MachineState.getMem; rw [keep'.mem]) (fun _ _ => rfl) rfl
        have scanT : Scanning a t' r step off (partnerWord h r step off) :=
          ⟨scan.ctrl.move (by unfold MachineState.getMem; rw [keep'.mem]), scan.len, scan.swept, scan.le⟩
        have pcT : t'.pc = TopSeek.loc l.seek 24 := by
          have := atRow.pc
          rw [ownerTree_siteHeight p, ← ownerTree_seek p] at this
          exact this
        have usg : usage h a t' = usage h a u := by simp only [usage, cnt', pad']
        have pay := spend_plain ok (y := usage h a t') (r' := reserve H (depth+1) .scan) (n := 15)
          (by rw [usg]) (by rw [usg]) (by rw [usg])
          (by rw [usg]; unfold phi reserve; omega)
        exact edge_of_leg (tag := .plain) (Leg.steps q run') pay
          (by unfold Budget.fuel Budget.blocks Ticket.fee; omega) rfl
          ⟨a, .scan r depth step off (partnerWord h r step off), phys', ret', regs.of_kept keep',
            ⟨stkT, othT, pcT, lo, inner, room, scanT, ⟨u, row, atRow⟩⟩, ok_least H _ _⟩

/-- Edge rule for the `.tip r depth` cut (CERT.8.2.4.1).
Takes the fixed entry-state premises `tab : Menu.Table t₀` and
`degree : ∀ k < 2, MenuMiss.degree t₀ k ≤ 7` (not carried in `LiveAt`, constant across the walk). -/
theorem edge_tip
    (phys : Physical (height p) q t₀ a u)
    (ret : Retained z tree q mark fs i j p t₀ u)
    (regs : TreeRegs u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.tip r depth))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat (depth+1) .tip) b)
    (tab : Signer.Scan.Stores.Menu.Table t₀)
    (degree : ∀ k < 2, Signer.MenuMiss.degree t₀ k ≤ 7) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  set h := height p
  set H := h.value.toNat
  set l := ownerTree p
  obtain ⟨stk, allRows, pc, ptr, leaf, hi, room⟩ := cut
  obtain ⟨pr, pstep, rEq, stk', wait, lo, _⟩ := stk.pop_info
  have big : 16 ≤ h.count := by cases h <;> decide
  have prGe : 2 ≤ pr := by unfold supplier at rEq; omega
  have entry := physicalEntry (l := l) phys.store leaf hi pc ptr room regs.ready phys.frozen tab degree
  obtain ⟨u', t, leg, res, ct', ft', _, upd, store'⟩ :=
    phys.store.leaf (l := l) leaf hi pc ptr room regs.ready phys.frozen phys.cache tab degree
  have memOut : ∀ x : Word, x.toNat < 0x1928 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨
      0x800000 ≤ x.toNat ∨ x = 0x100000 → t.getMem x = u.getMem x := by
    intro x hx
    have flo := entry.frame_lo
    have fsep := entry.apart
    have llo := entry.list_lo
    have lhi := entry.list_hi
    have own := entry.owner
    have x0 : x.toNat < 0x1928 ∨ (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨
        0x800000 ≤ x.toNat ∨ x.toNat = 0x100000 := by
      rcases hx with h1 | h2 | h3 | rfl
      · exact .inl h1
      · exact .inr (.inl h2)
      · exact .inr (.inr (.inl h3))
      · right; right; right; rfl
    apply res.frame
    · unfold Signer.OwnerMenu.Outside Signer.MenuMiss.Safe Signer.MenuMiss.menu
      omega
    · omega
    · omega
    · intro k hk
      have rng := Signer.OwnerTip.search_found hk
      omega
  obtain ⟨ret', cnt', pad'⟩ := ret.move memOut
  have memBelow : ∀ x : Word, 0x104000 ≤ x.toNat → x.toNat < (childLayout h).base r →
      t.getMem x = u.getMem x := by
    intro x xlo xhi
    have flo := entry.frame_lo
    have fsep := entry.apart
    apply res.frame (entry.outside x (by omega)) (by omega) (.inl (by omega))
    intro k hk
    have rng := Signer.OwnerTip.search_found hk
    omega
  obtain ⟨ps2, ends2, hd2⟩ := phys.heads2
  obtain ⟨ps3, ends3, hd3⟩ := phys.heads3
  have hd2' := heads_keep_above hd2 le_rfl (by decide) (by omega) memBelow
  have hd3' := heads_keep_above hd3 (by decide) le_rfl (by omega) memBelow
  have valid' := phys.valid.valid_bump lo hi room
  have store'' : Store h t (a.bump r).c := by
    simpa only [bump_eq] using store'
  have phys' : Physical h q t₀ (a.bump r) t :=
    ⟨valid', store'', ⟨ps2, ends2, hd2'⟩, ⟨ps3, ends3, hd3'⟩, ct', ft'⟩
  have ctrl100008 : t.getMem 0x100008 = u.getMem 0x100008 :=
    Heap.menu_keep entry res 0x100008 (by decide) (by decide) (by unfold frameNumber; omega)
  have regs' : TreeRegs t := by
    refine ⟨⟨res.ports.state, res.divisor.trans regs.ready.radix, res.ports.mode,
      res.ports.src, res.ports.len, res.ports.dst,
      res.position.trans (memOut 4320 (by decide)).symm,
      ctrl100008.trans (regs.ready.ctrl.trans (memOut 4320 (by decide)).symm)⟩,
      (res.saved .x3 (by decide)).trans regs.ctrl,
      (res.saved .x6 (by decide)).trans regs.root,
      (res.saved .x7 (by decide)).trans regs.mode⟩
  have keepFrame (x : Nat) (xhi : x < h.count) :
      t.getMem (framePtr x + 24) = u.getMem (framePtr x + 24) := by
    have w := (Heap.width h).2
    have xlt : x < 128 := by omega
    have rlt : r < 128 := by omega
    have fn := Lazy.frame_nat xlt
    have off : (24 : Word).toNat = 24 := rfl
    apply upd.keep
    · rw [BitVec.toNat_add_of_lt (by omega)]; omega
    · rw [BitVec.toNat_add_of_lt (by omega)]; omega
    · intro eq
      have e := congrArg BitVec.toNat eq
      rw [BitVec.toNat_add_of_lt (by omega), fn, Lazy.frame_nat rlt] at e
      omega
    · intro eq
      have e := congrArg BitVec.toNat eq
      rw [BitVec.toNat_add_of_lt (by omega), fn, Lazy.frame_nat rlt] at e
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
    refine (allRows x xlo xhi).move (keepFrame x xhi) (fun y hy => ?_) rfl
    simp only [Account.bump]
    have ne : y ≠ r := by rw [rEq]; unfold supplier; omega
    rw [if_neg ne]
  have pcT : t.pc = TopSeek.loc l.seek 18 := by
    rw [res.pc, Signer.OwnerTip.dispatch, regs.mode, if_pos rfl]
    change TopSeek.loc l.seek 65 + _ = _
    cases l <;> rfl
  have ptrT : t.getReg .x4 = framePtr (supplier pr pstep) :=
    (res.saved .x4 (by decide)).trans (ptr.trans (by rw [rEq]))
  have ctrlT : Control t pr pstep 0 := wait.ctrl.move (keepFrame pr wait.inner.2)
  have lenT : Lengths (a.bump r) pr pstep 1 := by
    rw [rEq]; exact wait.len.bump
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
  have usg := usage_bump_tip (a := a) (s := u) (t := t) leaf hi
  have ub := usage_bounds (s := t) valid'
  have dle : depth + 1 ≤ H := by
    have pw := stk.pow
    have hc := height_count_pow h
    have : 2 ^ (depth + 1) < 2 ^ (H + 1) := by rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
    omega
  have pay := spend_menu ok (y := usage h (a.bump r) t) (r' := reserve H depth .back)
    (n := 7*a.c r + 1838) usg.1 usg.2.1 ub.2.1 (by simp only [usage, cnt'])
    (by
      have hcnt : (usage h (a.bump r) t).cnt = (usage h a u).cnt := by simp only [usage, cnt']
      have hpad : (usage h (a.bump r) t).pad = (usage h a u).pad := by simp only [usage, pad']
      unfold phi reserve at *
      omega)
  have blk : (49 : Nat) = (Ticket.menu.fee (7*a.c r + 1838)).blocks := by decide
  refine edge_of_leg (tag := .menu) leg pay
    (by unfold Budget.fuel Budget.blocks Ticket.fee; omega) blk ?_
  refine ⟨a.bump r, .back pr depth pstep, phys', ret', regs', atT, ?_⟩
  rw [Cut.depth, phaseEq]
  exact ok_least H _ _

#print axioms edge_seek
#print axioms edge_tip
end Alias29.U2752.LogCap.OwnerWalk
