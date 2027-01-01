import SignLogCapWalkLive2752
import SignLogCapWalkMove2752
import SignLogCapWalkFrame2752

/-! The live state survives a write of one nonroot control word
`framePtr r + 24` (fact F2 of docs/reduction/Carbon3OwnerWalkLive.md,
section 2.3): the store, both root-child head banks, the menu cache,
the frozen words, the retained record and the tree registers.

Hypotheses: none. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.Owner
open Signer.Scan.Stores.Owner.LogRows (childLayout)
open Signer.Scan.Stores.OwnerOffer (count)
open LogHeads.Bucket.Site (head)
open LogHeads.Append (pointer)
open LogHeads.Bucket.Site.ChildInsert (frameSilent readyStep entryAt_congr)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Retry)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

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

/-- Memory that agrees away from one control word. -/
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
  have fz : ∀ x : Word, (x.toNat < 0x1928 ∨ (0x44000 ≤ x.toNat ∧ x.toNat < 0x48000) ∨
      0x800000 ≤ x.toNat) → t.getMem x = u.getMem x := fun x hx => w.far small (by omega)
  have pad : t.getMem 0x18f8 = u.getMem 0x18f8 := fz 0x18f8 (.inl (by decide))
  refine ⟨valid, next, ⟨ps2, e2, h2.move (fun k => w.ptr small (head_low 2 le_rfl (by omega) k))
      (fun x hx => w.ptr small (link_nat (used_nat le_rfl (by omega) hx).1
        (used_nat le_rfl (by omega) hx).2))⟩,
    ⟨ps3, e3, h3.move (fun k => w.ptr small (head_low 3 (by omega) le_rfl k))
      (fun x hx => w.ptr small (link_nat (used_nat (by omega) le_rfl hx).1
        (used_nat (by omega) le_rfl hx).2))⟩,
    by rw [entryAt_congr pad]; exact (frameSilent (fixed.framePool ((childLayout h).used_pool a.c))).cache phys.cache,
    by rw [entryAt_congr pad]; exact fun x hx => (fz x hx).trans (phys.frozen x hx),phys.depth⟩

theorem frame_word_ne {i j : Nat} (hi : i < 128) (hj : j < 128) {o : Nat} (ho : o < 64)
    (ne : o ≠ 24) : framePtr i + BitVec.ofNat 64 o ≠ framePtr j + 24 := by
  intro e
  have n := congrArg BitVec.toNat e
  rw [frame24_nat hj, BitVec.toNat_add, Lazy.frame_nat hi, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show o < 2^64 by omega), Nat.mod_eq_of_lt (by omega)] at n
  omega

/-- The placed rows survive a write of any frame's control word, the root's included. -/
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
    a.slots.move (frameSilent frame).keep (fun _ x hx => frame.pair x hx.used)
      (fixed 4376 (by unfold LogHeads.Bucket.Site.fixedAddr; decide))⟩,fixed⟩

/-- `Physical.cursor` for any frame, the root's included. -/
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
  have fz : ∀ x : Word, (x.toNat < 0x1928 ∨ (0x44000 ≤ x.toNat ∧ x.toNat < 0x48000) ∨
      0x800000 ≤ x.toNat) → t.getMem x = u.getMem x := fun x hx => w.far small (by omega)
  have pad : t.getMem 0x18f8 = u.getMem 0x18f8 := fz 0x18f8 (.inl (by decide))
  refine ⟨valid, next, ⟨ps2, e2, h2.move (fun k => w.ptr small (head_low 2 le_rfl (by omega) k))
      (fun x hx => w.ptr small (link_nat (used_nat le_rfl (by omega) hx).1
        (used_nat le_rfl (by omega) hx).2))⟩,
    ⟨ps3, e3, h3.move (fun k => w.ptr small (head_low 3 (by omega) le_rfl k))
      (fun x hx => w.ptr small (link_nat (used_nat (by omega) le_rfl hx).1
        (used_nat (by omega) le_rfl hx).2))⟩,
    by rw [entryAt_congr pad]; exact (frameSilent (fixed.framePool ((childLayout h).used_pool a.c))).cache phys.cache,
    by rw [entryAt_congr pad]; exact fun x hx => (fz x hx).trans (phys.frozen x hx),phys.depth⟩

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

#print axioms Physical.cursor
#print axioms Retained.cursor
#print axioms TreeRegs.cursor
#print axioms Physical.anyCursor
end Alias29.U2752.LogCap.OwnerWalk
