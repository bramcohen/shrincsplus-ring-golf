import SignHistoryPath
import SignHistoryRetry
import SignStoreDecode

/-! From the two successful history tests to the start of the tree walk.
The signer saves the failure arguments and counters, copies the salt,
decodes the coordinates and selects a profile without another HASH. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.Contest Alias29.SignRetry Alias29.Images
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t u : MachineState} {h : Hash} {n k : ℕ}
  {mark : Mark} {p : Place} {a : BitVec 256} {inv : Invariant} {st : St}

namespace Stores

/-- Two decoder ranges, five saved state words, two copied salt words
and two profile stores are the only possible changes since the reply. -/
def Unwritten (x : Word) : Prop :=
  Fields.Outside x ∧ x ∉ [0x1910,0x1918,0x1920,0x18d0,0x18d8,0x70000,0x70008,0x1900,0x1908]

theorem attached_frame (pc : t.pc = 0x13c0) (base : t.getReg .x2 = 0x18d0)
    (run : Steps image t 310 424 u) (x : Word) (hx : Unwritten x) :
    u.getMem x = t.getMem x := by
  let w := save.res.toState t
  let d := pay.res.toState w
  let v := Fields.suffix0 0x16dc d
  have wb : w.getReg .x2 = 0x18d0 := base
  have vb : v.getReg .x2 = 0x18d0 := base
  rw [attached_eq pc base run]
  refine Eq.trans ?_ ((Fields.frame0 0x16dc d x hx.1).trans
    (Eq.trans (b := w.getMem x) ?_ ?_))
  · change (profile.res.toState v).getMem x = v.getMem x
    apply Result.toState_getMem_frame
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl) <;> simp only [Addr.eval, E.eval, vb] <;>
      rintro rfl <;> exact absurd hx.2 (by decide)
  · change (pay.res.toState w).getMem x = w.getMem x
    apply Result.toState_getMem_frame
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, wb] <;>
      rintro rfl <;> exact absurd hx.2 (by decide)
  · apply Result.toState_getMem_frame
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, base] <;>
      rintro rfl <;> exact absurd hx.2 (by decide)

theorem retry_unwritten {x : Word} (hx : RetryWord x ∨ Bitmap.Region x) :
    Unwritten x ∧ Outside x := by
  rcases hx with (hx|hi)|region
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      unfold Unwritten Fields.Outside Outside <;> decide
  all_goals
    try unfold Bitmap.Region at region
    have bound : (0x58000 ≤ x.toNat ∧ x.toNat < 0x70000) ∨ 0xff6000 ≤ x.toNat := by omega
    refine ⟨⟨by unfold Fields.Outside; omega, ?_⟩, ?_, ?_, .inr (by omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd bound (by decide)
    all_goals rintro rfl; exact absurd bound (by decide)

def packCoords (first col slot row : Word) :=
  first ||| (col <<< (9 : Nat)) ||| (slot <<< (19 : Nat)) ||| (row <<< (28 : Nat))

private theorem coordinates (d : MachineState) :
    let v := Fields.suffix0 0x16dc d
    v.getMem 4336 = d.getReg .x16 ∧ v.getMem 4344 = d.getReg .x13 ∧
      v.getMem 4352 = d.getReg .x12 ∧ v.getMem 4328 = d.getMem 4160 &&& 511 ∧
    v.getMem 4320 = packCoords (d.getMem 4160 &&& 511) (d.getReg .x16) (d.getReg .x13) (d.getReg .x12) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def profileNumber (p : Place) : Nat :=
  (if p.2.1.val < 960 then 0 else 1) + (if p.2.2.2.val < 312 then 0 else 2)

private theorem profile_writes (base : u.getReg .x2 = 0x18d0)
    (col : u.getMem 4336 = BitVec.ofNat 64 p.2.1.val)
    (row : u.getMem 4352 = BitVec.ofNat 64 p.2.2.2.val) :
    (profile.res.toState u).getMem 0x1900 = BitVec.ofNat 64 (profileNumber p) ∧
      (profile.res.toState u).getMem 0x1908 = 0x710e0 := by
  simp only [Result.toState_getMem, profile.res, memEval, Addr.eval, E.eval, BinOp.eval, base]
  change (((if BitVec.ult (u.getMem 4336) 960 then 1#64 else 0) ^^^ 1) |||
    (((if BitVec.ult (u.getMem 4352) 312 then 1#64 else 0) ^^^ 1) <<< (1 : Nat))) =
    BitVec.ofNat 64 (profileNumber p) ∧ (0x710e0 : Word) = 0x710e0
  simp only [col, row, profileNumber, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    show (960 : Word).toNat = 960 from rfl, show (312 : Word).toNat = 312 from rfl,
    Nat.mod_eq_of_lt (by omega : p.2.1.val < 2^64),
    Nat.mod_eq_of_lt (by omega : p.2.2.2.val < 2^64)]
  split_ifs <;> exact ⟨rfl, trivial⟩

private theorem first_word (pick : Digest.pick mark a = some p) :
    a.extractLsb' 0 64 &&& 511 = BitVec.ofNat 64 p.1.val := by
  unfold Digest.pick at pick
  split at pick
  · dsimp only at pick
    split at pick
    · cases Option.some.inj pick
      apply BitVec.eq_of_toNat_eq
      let b := U2754.Digest.chunks a.toFin
      let j := b.2.1.val + 2^14 * (b.2.2.2.1.val + 4*b.2.2.2.2.2.1.val)
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
      change (a.toNat % 2^64 &&& 511) = (a.toNat%2^64 + 2^64*j)%512%2^64
      rw [Nat.and_two_pow_sub_one_eq_mod _ 9]
      omega
    · contradiction
  · contradiction

/-- Field coordinates and the initial quotient cursor at the tree walk. -/
structure Decoded (u : MachineState) (p : Place) : Prop where
  first : u.getMem 4328 = BitVec.ofNat 64 p.1.val
  column : u.getMem 4336 = BitVec.ofNat 64 p.2.1.val
  slot : u.getMem 4344 = BitVec.ofNat 64 p.2.2.1.val
  row : u.getMem 4352 = BitVec.ofNat 64 p.2.2.2.val
  packed : u.getMem 4320 = packCoords (BitVec.ofNat 64 p.1.val) (BitVec.ofNat 64 p.2.1.val)
    (BitVec.ofNat 64 p.2.2.1.val) (BitVec.ofNat 64 p.2.2.2.val)
  number : u.getMem 0x1900 = BitVec.ofNat 64 (profileNumber p)
  cursor : u.getMem 0x1908 = 0x710e0

private theorem finish_profile (base : u.getReg .x2 = 0x18d0)
    (first : u.getMem 4328 = BitVec.ofNat 64 p.1.val)
    (col : u.getMem 4336 = BitVec.ofNat 64 p.2.1.val)
    (slot : u.getMem 4344 = BitVec.ofNat 64 p.2.2.1.val)
    (row : u.getMem 4352 = BitVec.ofNat 64 p.2.2.2.val)
    (packed : u.getMem 4320 = packCoords (BitVec.ofNat 64 p.1.val) (BitVec.ofNat 64 p.2.1.val)
      (BitVec.ofNat 64 p.2.2.1.val) (BitVec.ofNat 64 p.2.2.2.val)) :
    Decoded (profile.res.toState u) p := by
  obtain ⟨number, cursor⟩ := profile_writes (p := p) base col row
  refine ⟨?_, ?_, ?_, ?_, ?_, number, cursor⟩
  all_goals simp only [Result.toState_getMem, profile.res, memEval, Addr.eval, E.eval, base]
  · exact first
  · exact col
  · exact slot
  · exact row
  · exact packed

private theorem decoded_body (base : t.getReg .x2 = 0x18d0) (args : Arguments t a p)
    (first : t.getMem 4160 &&& 511 = BitVec.ofNat 64 p.1.val) :
    Decoded (profile.res.toState (Fields.suffix0 0x16dc t)) p := by
  obtain ⟨col, slot, row, low, packed⟩ := coordinates t
  rw [first, args.column, args.slot, args.row] at packed
  exact finish_profile (u := Fields.suffix0 0x16dc t) (p := p) base
    (low.trans first) (col.trans args.column) (slot.trans args.slot) (row.trans args.row) packed

theorem save_pay_digest (base : t.getReg .x2 = 0x18d0) :
    (pay.res.toState (save.res.toState t)).getMem 4160 = t.getMem 4160 := by
  let w := save.res.toState t
  have wb : w.getReg .x2 = 0x18d0 := base
  refine Eq.trans (b := w.getMem 4160) ?_ ?_
  · change (pay.res.toState w).getMem 4160 = w.getMem 4160
    apply Result.toState_getMem_frame
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, wb] <;> decide
  · change (save.res.toState t).getMem 4160 = t.getMem 4160
    apply Result.toState_getMem_frame
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, base] <;> decide

theorem decoded (pc : t.pc = 0x13c0) (base : t.getReg .x2 = 0x18d0)
    (run : Steps image t 310 424 u) (args : Arguments t a p)
    (pick : Digest.pick mark a = some p) (digest : t.getMem 4160 = a.extractLsb' 0 64) :
    Decoded u p := by
  rw [attached_eq pc base run]
  have raw := save_pay_digest base
  refine decoded_body (a := a) (t := pay.res.toState (save.res.toState t)) base ?_ ?_
  · exact ⟨⟨args.row,args.slot⟩,args.valid,args.token,args.column⟩
  · rw [raw, digest, first_word pick]

#print axioms attached_frame
#print axioms decoded
end Stores

open SaltWire (seed message block)
open SaltWire.Machine (low high)

private theorem Ready.salt (ready : Ready entry h (2^25 - (n+1)) s) (a : BitVec 256) :
    let salt := Loop.nonce (Loop.baseOf entry h) (2^25) n
    (reply s a).getMem 4104 = BitVec.ofNat 64 salt.val ∧
    (reply s a).getMem 4112 = BitVec.ofNat 64 (salt.val / 2^64) := by
  intro salt
  have eq : block entry 3 (low (copied s)) (high (copied s)) = message entry salt := by
    have count : (copied s).getReg .x18 = BitVec.ofNat 64 (2^25 - (n+1)) := by
      change s.getReg .x25 + 0#64 = _
      rw [BitVec.add_zero, ready.ix]
    have same := SaltWire.stream_eq entry (h (seed entry)) (BitVec.ofNat 64 (2^25 - (n+1)))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show 2^25 - (n+1) = 2^25 - 1 - n by omega] at same
    unfold high low
    rw [count, show (copied s).getReg .x8 = _ from ready.lo,
      show (copied s).getReg .x9 = _ from ready.hi,
      show 2^25 - (n+1) = 2^25 - 1 - n by omega]
    exact same
  have lo := congrArg (fun q : Query => unpackWord q.2 1) eq
  have hi := congrArg (fun q : Query => unpackWord q.2 2) eq
  simp only [message, block, query_word 1 (by decide) _ (show 1 < 8*1 by decide)] at lo
  simp only [message, block, query_word 1 (by decide) _ (show 2 < 8*1 by decide)] at hi
  exact ⟨lo, hi⟩

/-- Entry to the tree walk after consuming one salt and one paid slot.
The failure handlers recover their arguments from the saved words. -/
structure AttachedEntry (entry : MachineState) (h : Hash) (s u : MachineState)
    (n k : ℕ) (a : BitVec 256) (p : Place) : Prop where
  pc : u.pc = 0x1b48
  base : u.getReg .x2 = 0x18d0
  row : u.getMem 0x1910 = Bitmap.addr3 p
  pair : u.getMem 0x1918 = Bitmap.addr2 p
  bit : u.getMem 0x1920 = Bitmap.mask p
  counter : u.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n)
  paid : (u.getMem 0x18d8).toNat + k = 26
  salt :
    let r := Loop.nonce (Loop.baseOf entry h) (2^25) n
    u.getMem 0x70000 = BitVec.ofNat 64 r.val ∧
      u.getMem 0x70008 = BitVec.ofNat 64 (r.val / 2^64)
  coords : Stores.Decoded u p
  memory : ∀ x, Stores.Unwritten x → u.getMem x = (reply s a).getMem x

theorem AttachedEntry.keep (hit : AttachedEntry entry h s u n k a p)
    (x : Word) (hx : RetryWord x ∨ Bitmap.Region x) : u.getMem x = s.getMem x := by
  obtain ⟨same, out⟩ := Stores.retry_unwritten hx
  exact (hit.memory x same).trans ((reply_frame s a).mem x out)

theorem AttachedEntry.protectedMemory (hit : AttachedEntry entry h s u n k a p) :
    Stores.Keeps s u := by
  intro x hx
  apply hit.keep
  left
  rcases hx with rfl|rfl|hi
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inr hi

theorem AttachedEntry.digest (hit : AttachedEntry entry h s u n k a p) : Check.Words u a := by
  unfold Check.Words
  refine ⟨hit.memory 4160 ?_, hit.memory 4168 ?_, hit.memory 4176 ?_, hit.memory 4184 ?_⟩
  all_goals unfold Stores.Unwritten Fields.Outside; decide

/-- The actual visit prefix. The paid counter increment cannot wrap,
including when there is no slot left for a retry. -/
theorem Live.attached (live : Live entry h mark inv (n+1) (k+1) st s)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p) :
    ∃ u, Steps image t 310 424 u ∧ AttachedEntry entry h s u n k a p := by
  have base := (pay.keep .x2 (by decide)).trans live.target.state
  obtain ⟨u,run,_,pc,ub,row,pair,bit,ix,paid,lo,hi⟩ := Stores.to_attached pay.pc base
  have raw : t.getMem 4160 = a.extractLsb' 0 64 :=
    (pay.memory _).trans (live.ready.call.answer a 0 (by decide))
  have pick := ((Digest.select_iff _ _ _ _).mp select).1
  obtain ⟨low, high⟩ := live.ready.salt a
  refine ⟨u,run,pc,ub,row.trans pay.row,pair.trans pay.pair,bit.trans pay.bit,?_,?_,
    ⟨lo.trans ((pay.memory _).trans low), hi.trans ((pay.memory _).trans high)⟩,
    Stores.decoded pay.pc base run pay.args pick raw,
    fun x hx => (Stores.attached_frame pay.pc base run x hx).trans (pay.memory x)⟩
  · have bound := live.fuel.2
    rw [ix, pay.counter, show 2^25 - (n+1) + 1 = 2^25 - n by omega]
  · have bound := live.paid
    rw [paid, pay.outside _ (by unfold Outside; decide), BitVec.toNat_add,
      show (1 : Word).toNat = 1 from rfl]
    omega

/-- Only the continuation at 0x1b48 remains for a selected answer.
The scan has already paid one compression for the digest. -/
def AttachedOnly (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (loop : PaidLoop St (BitVec 256)) : Prop :=
  ∀ n k st s, Live entry h mark inv (n+1) (k+1) st s →
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    ∀ p, Digest.select mark st.1 a = some p → 1 ≤ loop.charge n k st a ∧
    ∀ u, AttachedEntry entry h s u n k a p →
      Piece image h (after entry h mark inv n k (loop.visit n k st a)) u (loop.charge n k st a - 1)

theorem AttachedOnly.paidOnly {loop : PaidLoop St (BitVec 256)}
    (rest : AttachedOnly entry h mark inv loop) : PaidOnly entry h mark inv loop := by
  intro n k st s live i a p select
  obtain ⟨fee, tail⟩ := rest n k st s live p select
  refine ⟨fee, ?_⟩
  intro t pay
  obtain ⟨u, run, hit⟩ := live.attached select pay
  obtain ⟨_, done⟩ := tail u hit
  exact ⟨_, .steps run done⟩

#print axioms AttachedEntry.keep
#print axioms AttachedEntry.protectedMemory
#print axioms AttachedEntry.digest
#print axioms Live.attached
#print axioms AttachedOnly.paidOnly
end Alias29.U2752.Signer.Scan
