import SignLogCapWalkLive2752
import SignLogCapWalkMove2752
import SignLogCapWalkFrame2752
import SignLogCapWalkScanPaid2752

namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout)
open Signer.Scan.Stores.OwnerOffer (count)
open LogHeads.Bucket.Site (head)
open LogHeads.Append (pointer)
open LogHeads.Bucket.Site.ChildInsert (frameSilent readyStep)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
variable {h : Height} {q : Hash} {z tree t₀ u t : MachineState} {a b : Account} {r : Nat}
  {mark : Mark} {fs : History Place} {i j : Nat} {p : Place}

theorem frame24_nat (hi : r < 128) : (framePtr r + 24).toNat = 0x101000 + 64*r + 24 := by
  rw [BitVec.toNat_add, Lazy.frame_nat hi]
  change (0x101000 + 64*r + 24) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem frame24_away {x : Word} (hi : r < 128)
    (far : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) : x ≠ framePtr r + 24 := by
  intro e
  have n := congrArg BitVec.toNat e
  rw [frame24_nat hi] at n
  omega


def OneWord (r : Nat) (u t : MachineState) : Prop :=
  ∀ x, x ≠ framePtr r + 24 → t.getMem x = u.getMem x

theorem OneWord.far (w : OneWord r u t) (hi : r < 128) {x : Word}
    (hx : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) : t.getMem x = u.getMem x :=
  w x (frame24_away hi hx)

theorem OneWord.ptr (w : OneWord r u t) (hi : r < 128) {x : Word}
    (hx : 0x103008 ≤ x.toNat) : pointer t x = pointer u x := by
  rw [pointer, pointer, WordMem.getWord32_eq, WordMem.getWord32_eq,
    w.far hi (by rw [alignToDword_toNat]; omega)]

theorem OneWord.offers (w : OneWord r u t) (hi : r < 128) : count t = count u := by
  unfold count
  rw [WordMem.getWord32_eq, WordMem.getWord32_eq,
    w.far hi (by rw [alignToDword_toNat]; decide)]

theorem OneWord.padWord (w : OneWord r u t) (hi : r < 128) : pad t = pad u := by
  unfold pad
  rw [w.far hi (by decide)]

theorem OneWord.sums (w : OneWord r u t) (hi : r < 128) (h : Height) (a : Account) :
    usage h a t = usage h a u := by
  simp only [usage, w.offers hi, w.padWord hi]

theorem used_nat {c : Nat → Nat} {i : Nat} (lo : 2 ≤ i) (hi : i ≤ 3) {x : Word}
    (hx : RowUsed h c i x) : 0x104000 ≤ x.toNat ∧ x.toNat < 0x104000 + 72*24500 := by
  obtain ⟨m, _, cap, eq⟩ := hx
  have caps := root_caps h
  have start := (childLayout h).start
  have step : (childLayout h).prior 3 = (childLayout h).prior 2 + (childLayout h).cap 2 :=
    (childLayout h).step 2 (le_refl 2)
  rw [eq]
  unfold LogHeads.Bucket.Site.ChildInsert.Layout.slot LogHeads.Bucket.Site.ChildInsert.Layout.base
  rcases show i = 2 ∨ i = 3 by omega with rfl | rfl <;> omega

theorem link_nat {x : Word} (lo : 0x104000 ≤ x.toNat) (hi : x.toNat < 0x104000 + 72*24500) :
    0x103008 ≤ (x+28).toNat := by
  rw [BitVec.toNat_add]
  change 0x103008 ≤ (x.toNat + 28) % 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem head_low (i : Nat) (lo : 2 ≤ i) (hi : i ≤ 3) (k : Fin 128) :
    0x103008 ≤ (head ((childLayout h).limit i) k).toNat := by
  have caps := root_caps h
  have cap : (childLayout h).cap i = 12250 := by
    rcases show i = 2 ∨ i = 3 by omega with rfl | rfl
    · exact caps.1
    · exact caps.2
  rw [(childLayout h).head_nat lo cap]
  unfold LogHeads.Bucket.Site.ChildInsert.Layout.base
  omega

theorem Physical.cursor (phys : Physical h q t₀ a u) (lo : 2 ≤ r) (hi : r < 2*h.count)
    (w : OneWord r u t) (valid : Account.Valid h b) (same : b.c = a.c) : Physical h q t₀ b t := by
  have top : h.count ≤ 64 := by cases h <;> decide
  have small : r < 128 := by omega
  obtain ⟨next, fixed⟩ := phys.store.cursor lo hi w
  obtain ⟨ps2, e2, h2⟩ := phys.heads2
  obtain ⟨ps3, e3, h3⟩ := phys.heads3
  obtain ⟨bc, bs⟩ := b
  dsimp only at same
  subst same
  refine ⟨valid, next, ⟨ps2, e2, h2.move (fun k => w.ptr small (head_low 2 le_rfl (by omega) k))
      (fun x hx => w.ptr small (link_nat (used_nat le_rfl (by omega) hx).1
        (used_nat le_rfl (by omega) hx).2))⟩,
    ⟨ps3, e3, h3.move (fun k => w.ptr small (head_low 3 (by omega) le_rfl k))
      (fun x hx => w.ptr small (link_nat (used_nat (by omega) le_rfl hx).1
        (used_nat (by omega) le_rfl hx).2))⟩,
    (frameSilent (fixed.framePool ((childLayout h).used_pool a.c))).cache phys.cache,
    fun x hx => (w.far small (by omega)).trans (phys.frozen x hx)⟩

theorem frame_word_ne {i j : Nat} (hi : i < 128) (hj : j < 128) {o : Nat} (ho : o < 64)
    (ne : o ≠ 24) : framePtr i + BitVec.ofNat 64 o ≠ framePtr j + 24 := by
  intro e
  have n := congrArg BitVec.toNat e
  rw [frame24_nat hj, BitVec.toNat_add, Lazy.frame_nat hi, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show o < 2^64 by omega), Nat.mod_eq_of_lt (by omega)] at n
  omega


theorem placed_anyCursor {c : Nat → Nat} {j : Nat} (a : Heap.Placed (childLayout h) h u c)
    (lo : 1 ≤ j) (hi : j < 2*h.count)
    (keep : ∀ z, z ≠ framePtr j+24 → t.getMem z = u.getMem z) :
    Heap.Placed (childLayout h) h t c := by
  have top : h.count ≤ 64 := by cases h <;> decide
  refine ⟨a.toInventory.same lo hi keep, fun i lo' hi' => ?_, fun i lo' hi' => ?_⟩
  · have e := keep (framePtr i + BitVec.ofNat 64 0) (frame_word_ne (by omega) (by omega)
      (by omega) (by omega))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
    rw [← a.bases i lo' hi']
    unfold Heap.beginAt TopSeek.first
    rw [e]
  · have e := keep (framePtr i + BitVec.ofNat 64 8) (frame_word_ne (by omega) (by omega)
      (by omega) (by omega))
    rw [← a.limits i lo' hi']
    unfold Heap.limitAt TopSeek.word
    rw [show alignToDword (BitVec.ofNat 64 8) = BitVec.ofNat 64 8 from rfl, e]

theorem Store.anyCursor {c : Nat → Nat} {j : Nat} (a : Store h u c) (lo : 1 ≤ j)
    (hi : j < 2*h.count) (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = u.getMem z) :
    Store h t c ∧ LogHeads.Bucket.Site.Fixed u t := by
  have top : h.count ≤ 64 := by cases h <;> decide
  have small : j < 128 := by omega
  have fixed : LogHeads.Bucket.Site.Fixed u t := by
    intro z hz
    apply mem
    intro eq
    have addr := Lazy.frame_nat small
    have off : (24 : Word).toNat = 24 := rfl
    unfold LogHeads.Bucket.Site.fixedAddr at hz
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at hz
    omega
  have frame := fixed.framePool ((childLayout h).used_pool c)
  exact ⟨⟨placed_anyCursor a.placed lo hi mem, a.fields.move small (fun z _ _ _ ne => mem z ne),
    a.slots.move (frameSilent frame).keep (fun _ x hx => frame.pair x hx.used)⟩,fixed⟩


theorem Physical.anyCursor (phys : Physical h q t₀ a u) (lo : 1 ≤ r) (hi : r < 2*h.count)
    (w : OneWord r u t) (valid : Account.Valid h b) (same : b.c = a.c) : Physical h q t₀ b t := by
  have top : h.count ≤ 64 := by cases h <;> decide
  have small : r < 128 := by omega
  obtain ⟨next, fixed⟩ := phys.store.anyCursor lo hi w
  obtain ⟨ps2, e2, h2⟩ := phys.heads2
  obtain ⟨ps3, e3, h3⟩ := phys.heads3
  obtain ⟨bc, bs⟩ := b
  dsimp only at same
  subst same
  refine ⟨valid, next, ⟨ps2, e2, h2.move (fun k => w.ptr small (head_low 2 le_rfl (by omega) k))
      (fun x hx => w.ptr small (link_nat (used_nat le_rfl (by omega) hx).1
        (used_nat le_rfl (by omega) hx).2))⟩,
    ⟨ps3, e3, h3.move (fun k => w.ptr small (head_low 3 (by omega) le_rfl k))
      (fun x hx => w.ptr small (link_nat (used_nat (by omega) le_rfl hx).1
        (used_nat (by omega) le_rfl hx).2))⟩,
    (frameSilent (fixed.framePool ((childLayout h).used_pool a.c))).cache phys.cache,
    fun x hx => (w.far small (by omega)).trans (phys.frozen x hx)⟩

theorem Retained.cursor (ret : Retained z tree q mark fs i j p t₀ u) (hi : r < 128)
    (w : OneWord r u t) : Retained z tree q mark fs i j p t₀ t := by
  refine ⟨ret.retry.move (fun x hx => w.far hi (by
      have := saved_protected hx
      unfold Protected at this
      omega)),
    (w.far hi (by decide)).trans ret.link,
    ret.header.fixed (fun x hx => w.far hi (by omega)),
    ?_, (w.far hi (by decide)).trans ret.path, ?_,
    (w.far hi (by decide)).trans ret.pos, by rw [w.padWord hi]; exact ret.padLt⟩
  · obtain ⟨n, e⟩ := ret.row
    exact ⟨n, (w.far hi (by decide)).trans e⟩
  · intro k hk m hm
    have ptr := Signer.OfferZero.ptr_nat hk hm
    rw [w.far hi (by omega)]
    exact ret.offers k hk m hm

theorem TreeRegs.cursor (tr : TreeRegs u) (hi : r < 128) (w : OneWord r u t)
    (regs : RegsPreserved (.x1 :: TopSeek.scratch) u t) : TreeRegs t :=
  ⟨readyStep tr.ready regs (fun x hx => w.far hi (by omega)),
    (regs .x3 (by decide)).trans tr.ctrl, (regs .x6 (by decide)).trans tr.root,
    (regs .x7 (by decide)).trans tr.mode⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout remaining rowCap)
open Signer.Scan.Attached.Route (height)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Returned)
open TopSeek (stateAddr incWord)
theorem rowCap_sibling (cs : List Nat) (i r : Nat) :
    rowCap cs i (2*r+1) = rowCap cs i (2*r) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [rowCap, rowCap]
    by_cases e : 2*r < 2*i
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega), ih]

theorem cap_side (h : Height) (r step : Nat) :
    (childLayout h).cap (supplier r step) = (childLayout h).cap (2*r) ∧
    (childLayout h).cap (peer r step) = (childLayout h).cap (2*r) := by
  have sib : (childLayout h).cap (2*r+1) = (childLayout h).cap (2*r) :=
    rowCap_sibling _ 1 r
  by_cases e : step % 2 = 0
  · rw [show supplier r step = 2*r by unfold supplier; omega,
      show peer r step = 2*r+1 by unfold peer; omega]
    exact ⟨rfl, sib⟩
  · rw [show supplier r step = 2*r+1 by unfold supplier; omega,
      show peer r step = 2*r by unfold peer; omega]
    exact ⟨sib, rfl⟩

theorem count_le (h : Height) : h.count ≤ 64 := by cases h <;> decide

theorem remaining_child (h : Height) {r : Nat} (lo : 1 ≤ r) (e : Nat) (he : e < 2) :
    remaining h (2*r+e) = remaining h r - 1 := by
  unfold remaining
  rw [show (2*r+e).log2 = r.log2 + 1 by rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega]
  omega

theorem frame24_ne {x r : Nat} (hx : x < 128) (hr : r < 128) (ne : x ≠ r) :
    framePtr x + 24 ≠ framePtr r + 24 := by
  intro e
  have n := congrArg BitVec.toNat e
  rw [frame24_nat hx, frame24_nat hr] at n
  omega

theorem record_slot {h : Height} {u v : MachineState} {c : Nat → Nat} {x m k : Nat}
    (store : Store h u c) (same : v.mem = u.mem) (lo : 2 ≤ x) (hi : x < 2*h.count)
    (rec : Lazy.Records v x k) (le : m ≤ k) :
    (Lazy.record v x m).toNat = (childLayout h).slot x m := by
  rw [rec.addr le]
  have base := store.placed.bases x lo hi
  have e : TopSeek.first v (framePtr x) = TopSeek.first u (framePtr x) := by
    rw [TopSeek.first, TopSeek.first, MachineState.getMem, MachineState.getMem, same]
  rw [e]
  exact congrArg (· + 32*m) base

theorem word_hit {w : MachineState} {r step : Nat} (old : Word) (X : BitVec 32)
    (stored : w.getMem (framePtr r + 24) = replaceWord32 old 1 X)
    (step0 : (extractWord32 old 0).zeroExtend 64 = BitVec.ofNat 64 step) :
    Control w r step (X.zeroExtend 64) := by
  constructor
  · change (extractWord32 (w.getMem (framePtr r+24)) 0).zeroExtend 64 = _
    rw [stored, (WordMem.extractWord32_replaceWord32_other old X).2]
    exact step0
  · change (extractWord32 (w.getMem (framePtr r+24)) 1).zeroExtend 64 = _
    rw [stored, (WordMem.extractWord32_replaceWord32_same old X).2]

theorem word_inc {w : MachineState} {r step : Nat} (old : Word)
    (stored : w.getMem (framePtr r + 24) =
      replaceWord32 (replaceWord32 old 0 ((BitVec.ofNat 64 step + 1).truncate 32)) 1 0)
    (small : step + 1 < 2^32) : Control w r (step+1) 0 := by
  constructor
  · change (extractWord32 (w.getMem (framePtr r+24)) 0).zeroExtend 64 = _
    rw [stored, (WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]
    apply BitVec.eq_of_toNat_eq
    have e1 : (1 : Word).toNat = 1 := rfl
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_add, BitVec.toNat_ofNat, e1]
    omega
  · change (extractWord32 (w.getMem (framePtr r+24)) 1).zeroExtend 64 = _
    rw [stored, (WordMem.extractWord32_replaceWord32_same _ _).2]
    rfl

theorem cursor_word {x : Word} {n : Nat} (hx : x.toNat = n) (small : n + 32 < 2^32) :
    ((x+32).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (n+32) := by
  apply BitVec.eq_of_toNat_eq
  have e32 : (32 : Word).toNat = 32 := rfl
  simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, hx, e32]
  omega

variable {z tree t₀ u : MachineState} {q : Hash} {mark : Mark} {fs : History Place}
  {i j : Nat} {p : Place} {a : Account} {b : Budget} {r depth step off : Nat} {cur : Word}


theorem valid_scan {h : Height} (valid : Account.Valid h a) (len : Lengths a r step 1)
    (lo : 2 ≤ r) (hi : r < h.count) {v : Nat}
    (swept : a.swept r + v = tested step (a.swept r + v - tested step 0))
    (room : a.swept r + v - tested step 0 ≤ (step+1)/2) :
    Account.Valid h (a.scan r v) := by
  refine ⟨valid.cap, fun x lo' hi' => ?_⟩
  by_cases e : x = r
  · subst e
    simp only [Account.scan]
    have sides := cap_side h x step
    have c1 := valid.cap (supplier x step) (by unfold supplier; omega) (by unfold supplier; omega)
    have c2 := valid.cap (peer x step) (by unfold peer; omega) (by unfold peer; omega)
    rw [swept]
    apply tested_bound _ _ room
    · rw [← sides.1]; have := len.draw; omega
    · rw [← sides.2]; have := len.other; unfold width at this; omega
  · simp only [Account.scan, if_neg e]
    exact valid.swept x lo' hi'

theorem edge_scan (phys : Physical (height p) q t₀ a u)
    (ret : Retained z tree q mark fs i j p t₀ u) (regs : TreeRegs u)
    (cut : At (height p) (ownerTree p) (ownerTop p) a u (.scan r depth step off cur))
    (ok : OK (height p).value.toNat (usage (height p) a u)
      (reserve (height p).value.toNat (depth+1) .scan) b) :
    Edge q (Returned z tree q mark fs i j p) (LiveAt z tree q mark fs i j p t₀) b u := by
  obtain ⟨stack, others, _, lo, hi, room, scanning, v, row, atRow⟩ := cut
  have top := count_le (height p)
  have small : r < 128 := by omega
  have sm := row.small
  have seen := row.seen
  have ptr : stateAddr u = framePtr r + 24 := by rw [stateAddr, atRow.ptr]
  have same : v.mem = u.mem := atRow.mem.symm
  rcases atRow.scanPaid row (by omega) seen with
    ⟨k, w, klt, _, _, run, pc', wr, sides⟩ | ⟨w, _, run, pc', wr, inc⟩
  · 
    have ow : OneWord r u w := fun x hx => wr.keep x (by rw [ptr]; exact hx)
    have tested_eq : a.swept r + (k+1) = tested step (a.swept r + (k+1) - tested step 0) := by
      rw [scanning.swept]; unfold tested; omega
    have valid' := valid_scan phys.valid scanning.len lo hi tested_eq
      (by rw [scanning.swept]; unfold tested; unfold Lazy.count at klt; omega)
    have phys' := phys.cursor lo (by omega) ow valid' rfl
    have ret' := ret.cursor small ow
    have regs' := regs.cursor small ow wr.regs
    have sideCap := cap_side (height p) r step
    have cS := phys.valid.cap (supplier r step) (by unfold supplier; omega)
      (by unfold supplier; omega)
    have cP := phys.valid.cap (peer r step) (by unfold peer; omega) (by unfold peer; omega)
    have dr := scanning.len.draw
    have ot := scanning.len.other
    have drawSlot : (Lazy.drawn v r step).toNat = (childLayout (height p)).slot (supplier r step) (step/2) :=
      record_slot phys.store same (by unfold Lazy.source; omega) (by unfold Lazy.source; omega)
        row.input (by omega)
    have hitSlot : (Lazy.partner v r step (off+k)).toNat =
        (childLayout (height p)).slot (peer r step) (off+k) :=
      record_slot phys.store same (by unfold Lazy.peer; omega) (by unfold Lazy.peer; omega)
        row.others (by omega)
    have rS : remaining (height p) (supplier r step) = remaining (height p) r - 1 :=
      remaining_child _ (by omega) _ (by omega)
    have rP : remaining (height p) (peer r step) = remaining (height p) r - 1 :=
      remaining_child _ (by omega) _ (by omega)
    have slotBound : (childLayout (height p)).slot (peer r step) (off+k) + 32 < 2^32 := by
      have f := row.others.formed.trans row.others.high
      have ad := row.others.addr (i := off+k) (by omega)
      unfold MEMORY_BYTES at f
      rw [← hitSlot]
      unfold Lazy.partner
      rw [ad]
      omega
    have atDraw : AtDepth (childLayout (height p)) (a.scan r (k+1)).c (remaining (height p))
        (remaining (height p) r - 1) (Lazy.drawn v r step) :=
      ⟨supplier r step, step/2, by unfold supplier; omega, by show step/2 < a.c (supplier r step); omega,
        by omega, drawSlot, rS⟩
    have atHit : AtDepth (childLayout (height p)) (a.scan r (k+1)).c (remaining (height p))
        (remaining (height p) r - 1) (Lazy.partner v r step (off+k)) :=
      ⟨peer r step, off+k, by unfold peer; omega,
        by show off+k < a.c (peer r step); rw [ot]; unfold width; unfold Lazy.count at klt; omega,
        by unfold Lazy.count at klt; unfold width at ot; omega, hitSlot, rP⟩
    have stored : w.getMem (framePtr r + 24) =
        replaceWord32 (u.getMem (framePtr r + 24)) 1
          ((Lazy.partner v r step (off+k) + 32).truncate 32) := by
      have := wr.stored; rw [ptr] at this; exact this
    have ctrl' : Control w r step (partnerWord (height p) r step (off+k+1)) := by
      have c := word_hit (u.getMem (framePtr r + 24)) _ stored scanning.ctrl.step
      rw [cursor_word hitSlot slotBound] at c
      unfold partnerWord
      have e : (childLayout (height p)).slot (peer r step) (off+k) + 32 =
          (childLayout (height p)).slot (peer r step) (off+k+1) := by
        unfold LogHeads.Bucket.Site.ChildInsert.Layout.slot; omega
      rw [← e]
      exact c
    have cut' : At (height p) (ownerTree p) (ownerTop p) (a.scan r (k+1)) w
        (.pair r depth step (off+k+1)) := by
      refine ⟨stack.scan (k+1) (fun x hx => ow _ (frame24_ne (by omega) small (by omega))),
        fun r' lo' hi' ne => (others r' lo' hi' ne).move
          (ow _ (frame24_ne (by omega) small ne)) (fun _ _ => rfl)
          (by simp only [Account.scan, if_neg ne]),
        pc', wr.frame.trans atRow.ptr, lo, hi, room,
        .inr ⟨step, off+k+1, by omega, ctrl', scanning.len.retain (fun _ _ => rfl), ?_,
          by unfold width; unfold Lazy.count at klt; omega⟩, ?_, ?_⟩
      · simp only [Account.scan]
        rw [scanning.swept, show off+k+1 = off+(k+1) by omega, tested_scan]
        exact if_pos trivial
      · rcases sides with ⟨x17, x18⟩ | ⟨x17, x18⟩
        · rw [x17]; exact atDraw
        · rw [x17]; exact atHit
      · rcases sides with ⟨x17, x18⟩ | ⟨x17, x18⟩
        · rw [x18]; exact atHit
        · rw [x18]; exact atDraw
    have U := usage_scan (h := height p) (a := a) (s := u) (t := u) lo hi (k+1)
    have B := usage_bounds (s := u) valid'
    rw [← ow.sums small] at U B
    have cnt : (usage (height p) (a.scan r (k+1)) w).cnt = (usage (height p) a u).cnt := by
      rw [ow.sums small]; rfl
    have pad' : (usage (height p) (a.scan r (k+1)) w).pad = (usage (height p) a u).pad := by
      rw [ow.sums small]; rfl
    have pay := spend_plain (n := 4*k+22)
      (r' := reserve (height p).value.toNat (depth+1) .pair) ok U.1 U.2.1 cnt (by
        simp only [phi, reserve]
        rw [U.2.2.1, U.2.2.2.1, U.2.2.2.2, U.1, U.2.1, pad']
        have := B.2.2.1
        rw [U.2.2.1] at this
        omega)
    refine Edge.step .plain (4*k+22) _ pay (by simp [Ticket.fee, Budget.fuel])
      (.steps (o := 0) run (.next (.inr ?_)))
    refine ⟨a.scan r (k+1), .pair r depth step (off+k+1), phys', ret', ?_, cut', ok_least _ _ _⟩
    simp only [Cut.isOffer, Bool.false_eq_true, if_false]
    exact regs'
  · 
    have ow : OneWord r u w := fun x hx => wr.keep x (by rw [ptr]; exact hx)
    have le := scanning.le
    have tested_eq : a.swept r + (Lazy.count step - off) =
        tested step (a.swept r + (Lazy.count step - off) - tested step 0) := by
      rw [scanning.swept]; unfold tested; omega
    have valid' := valid_scan phys.valid scanning.len lo hi tested_eq
      (by rw [scanning.swept]; unfold tested; unfold Lazy.count; unfold width at le; omega)
    have phys' := phys.cursor lo (by omega) ow valid' rfl
    have ret' := ret.cursor small ow
    have regs' := regs.cursor small ow wr.regs
    have stored : w.getMem (framePtr r + 24) =
        replaceWord32 (replaceWord32 (u.getMem (framePtr r + 24)) 0
          ((BitVec.ofNat 64 step + 1).truncate 32)) 1 0 := by
      have := wr.stored
      rw [incWord, ptr, atRow.step] at this
      exact this
    have idle : Idle (a.scan r (Lazy.count step - off)) w r (step+1) := by
      refine ⟨word_inc _ stored (by omega), scanning.len.next.retain (fun _ _ => rfl), ?_⟩
      simp only [Account.scan]
      rw [scanning.swept, ← tested_scan,
        show off + (Lazy.count step - off) = (step+1)/2 by unfold Lazy.count; unfold width at le; omega,
        tested_advance]
      exact if_pos trivial
    have cut' : At (height p) (ownerTree p) (ownerTop p) (a.scan r (Lazy.count step - off)) w
        (.down r depth (step+1)) := by
      refine ⟨stack.scan _ (fun x hx => ow _ (frame24_ne (by omega) small (by omega))),
        fun r' lo' hi' => ?_, pc', wr.frame.trans atRow.ptr, lo, hi, room, idle⟩
      by_cases ne : r' = r
      · subst ne; exact .inl ⟨step+1, idle⟩
      · exact (others r' lo' hi' ne).move (ow _ (frame24_ne (by omega) small ne))
          (fun _ _ => rfl) (by simp only [Account.scan, if_neg ne])
    have U := usage_scan (h := height p) (a := a) (s := u) (t := u) lo hi (Lazy.count step - off)
    have B := usage_bounds (s := u) valid'
    rw [← ow.sums small] at U B
    have cnt : (usage (height p) (a.scan r (Lazy.count step - off)) w).cnt =
        (usage (height p) a u).cnt := by
      rw [ow.sums small]; rfl
    have pad' : (usage (height p) (a.scan r (Lazy.count step - off)) w).pad =
        (usage (height p) a u).pad := by
      rw [ow.sums small]; rfl
    have pay := spend_plain (n := 4*(Lazy.count step - off)+18)
      (r' := reserve (height p).value.toNat (depth+1) .down) ok U.1 U.2.1 cnt (by
        simp only [phi, reserve]
        rw [U.2.2.1, U.2.2.2.1, U.2.2.2.2, U.1, U.2.1, pad']
        have := B.2.2.1
        rw [U.2.2.1] at this
        omega)
    refine Edge.step .plain (4*(Lazy.count step - off)+18) _ pay (by simp [Ticket.fee, Budget.fuel])
      (.steps (o := 0) run (.next (.inr ?_)))
    refine ⟨a.scan r (Lazy.count step - off), .down r depth (step+1), phys', ret', ?_, cut',
      ok_least _ _ _⟩
    simp only [Cut.isOffer, Bool.false_eq_true, if_false]
    exact regs'
end

end Alias29.U2752.LogCap.OwnerWalk
