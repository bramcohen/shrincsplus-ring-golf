import SignLogPaid2752
import SignHistoryAttached

/-!
Main's paid prologue (`SignStoreVisit`, `SignStoreDecode`, `SignHistoryAttached`) on
`SignerLog.image`: from `Paying` at `0x13c0` through the saves, the decoder at `0x16dc` and the
profile selection, to the tree walk at `0x1b48`. The words at idx 240–722 are clear, so the
statements are main's with `im` in place of `image`.

* `Stores.save_run'`, `pay_run'`, `profile_run'`, `enter_decode'`, `decode'`, `to_attached'`,
  `attached_eq'`, `attached_frame'`, `decoded'`: main's lemmas, on `im`.
* `Ready.attached'`: this prefix from the selected digest, state pointer and paid count.
* `Live.attached'`: main's `Live.attached`, selected by `selectPhys`. The entry to the tree walk
  holds after 310 steps on `im`.
* `AttachedOnly'`, `AttachedOnly'.paidOnly`: main's reduction of `PaidOnly` to the continuation at
  `0x1b48`, for `Live'`, `after'` and `selectPhys`.

The private, image-free helpers of those modules are copied verbatim.
-/
set_option autoImplicit false

namespace Alias29.U2752.Signer.Scan.Stores
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.Contest Alias29.SignRetry Alias29.Images
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.U2752.SignerLog.History (im)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t u : MachineState} {h : Hash} {n k : ℕ}
  {mark : Mark} {p : Place} {a : BitVec 256} {inv : Invariant} {st : St}

private theorem code_at' : CodeAt im 0x13c0 (saveCode ++ payCode ++ profileCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s : MachineState}

theorem save_run' (pc : s.pc = 0x13c0) (base : s.getReg .x2 = 0x18d0) :
    Steps im s 3 3 (save.res.toState s) ∧ Keeps s (save.res.toState s) := by
  have code : CodeAt im 0x13c0 saveCode := CodeAt.sub code_at' 0 3 (by decide)
  refine ⟨symRun_sound save code s pc ?_, ?_⟩
  · simp only [Result.obligs, save.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  · intro p hp
    apply Result.toState_getMem_frame
    simp only [save.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, base] <;>
      rintro rfl <;> exact absurd hp.bounds (by decide)

theorem pay_run' (pc : s.pc = 0x13cc) (base : s.getReg .x2 = 0x18d0) :
    Steps im s 11 11 (pay.res.toState s) ∧ Keeps s (pay.res.toState s) := by
  have code : CodeAt im 0x13cc payCode := CodeAt.sub code_at' 3 11 (by decide)
  refine ⟨symRun_sound pay code s pc ?_, ?_⟩
  · simp only [Result.obligs, pay.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  · intro p hp
    apply Result.toState_getMem_frame
    simp only [pay.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, base] <;>
      rintro rfl <;> exact absurd hp.bounds (by decide)

theorem profile_run' (pc : s.pc = 0x13f8) (base : s.getReg .x2 = 0x18d0) :
    Steps im s 13 13 (profile.res.toState s) ∧ Keeps s (profile.res.toState s) := by
  have code : CodeAt im 0x13f8 profileCode := CodeAt.sub code_at' 14 13 (by decide)
  refine ⟨symRun_sound profile code s pc ?_, ?_⟩
  · simp only [Result.obligs, profile.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  · intro p hp
    apply Result.toState_getMem_frame
    simp only [profile.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl|rfl) <;> simp only [Addr.eval, E.eval, base] <;>
      rintro rfl <;> exact absurd hp.bounds (by decide)

/-- Both history pointers and mask, updated counters and the copied
salt are available at decoder entry. No assumptions on their values. -/
theorem enter_decode' (pc : s.pc = 0x13c0) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps im s 14 14 t ∧ Keeps s t ∧ t.pc = 0x16dc ∧ t.getReg .x1 = 0x13f8 ∧ t.getReg .x2 = 0x18d0 ∧
      t.getMem 0x1910 = s.getReg .x18 ∧ t.getMem 0x1918 = s.getReg .x19 ∧
      t.getMem 0x1920 = s.getReg .x20 ∧ t.getMem 0x18d0 = s.getReg .x25 ∧
      t.getMem 0x18d8 = s.getMem 0x18d8 + 1 ∧
      t.getMem 0x70000 = s.getMem 4104 ∧ t.getMem 0x70008 = s.getMem 4112 := by
  obtain ⟨r, h⟩ := save_run' pc base
  obtain ⟨q, g⟩ := pay_run' (s := save.res.toState s) rfl base
  refine ⟨_, r.trans q, h.trans g, rfl, rfl, base, ?_⟩
  simp only [Result.toState_getMem, Result.toState_getReg, save.res, pay.res,
    memEval, Addr.eval, E.eval, RegFile.get, BinOp.eval, base]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


private theorem decode_at' : Fields.Here im 0x16dc :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s t : MachineState}

private theorem returned (link : s.getReg .x1 = 0x13f8) (h : Fields.Returned s t) :
    t.pc = 0x13f8 ∧ t.getReg .x2 = s.getReg .x2 := by
  refine ⟨h.1.trans (by rw [link]; decide), ?_⟩
  exact congrArg (fun p => p.2.1) h.2

/-- The 283 instructions are the same relocated decoder as in the
field proof. Its two output intervals miss the protected words. -/
theorem decode' (pc : s.pc = 0x16dc) (link : s.getReg .x1 = 0x13f8) :
    ∃ t, Steps im s 283 397 t ∧ Keeps s t ∧ Fields.Preserve s t ∧
      t.pc = 0x13f8 ∧ t.getReg .x2 = s.getReg .x2 := by
  have run := Fields.part0 decode_at' s pc
  have frame := Fields.frame0 0x16dc s
  refine ⟨_, run.1, ?_, frame, returned link run.2⟩
  intro p hp
  apply frame
  have := hp.bounds
  unfold Fields.Outside
  omega

private theorem profile_word (base : s.getReg .x2 = 0x18d0) (p : Word)
    (h : p ≠ 0x1900 ∧ p ≠ 0x1908) :
    (profile.res.toState s).getMem p = s.getMem p := by
  apply Result.toState_getMem_frame
  simp only [profile.res, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl|rfl) <;> simp only [Addr.eval, E.eval, base]
  · exact h.2
  · exact h.1

/-- From a successful bitmap check to the jump to 0x1b48. The five
words saved in the state and the two salt words copied into the
field buffer survive the decoder and profile selection. -/
theorem to_attached' (pc : s.pc = 0x13c0) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps im s 310 424 t ∧ Keeps s t ∧ t.pc = 0x1b48 ∧
      t.getReg .x2 = 0x18d0 ∧
      t.getMem 0x1910 = s.getReg .x18 ∧ t.getMem 0x1918 = s.getReg .x19 ∧
      t.getMem 0x1920 = s.getReg .x20 ∧ t.getMem 0x18d0 = s.getReg .x25 ∧
      t.getMem 0x18d8 = s.getMem 0x18d8 + 1 ∧
      t.getMem 0x70000 = s.getMem 4104 ∧ t.getMem 0x70008 = s.getMem 4112 := by
  obtain ⟨u, r, hr, upc, link, ub, a, b, c, d, e, f, g⟩ := enter_decode' pc base
  obtain ⟨v, q, hq, frame, vpc, vb⟩ := decode' upc link
  have x2 := vb.trans ub
  obtain ⟨w, hw⟩ := profile_run' vpc x2
  refine ⟨_, (r.trans q).trans w, (hr.trans hq).trans hw, rfl, x2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    refine (profile_word x2 _ (by decide)).trans ((frame _ (by unfold Fields.Outside; decide)).trans ?_)
    assumption

private theorem same_end' {u : MachineState} {n c d : Nat}
    (r : Steps im s n c t) (q : Steps im s n d u) : t = u := by
  induction r generalizing d with
  | refl => cases q; rfl
  | step op step _ ih =>
    cases q with
    | step op' step' tail =>
      cases Option.some.inj (op.symm.trans op')
      cases Option.some.inj (step.symm.trans step')
      exact ih tail

/-- Identify the endpoint of `to_attached'` for further register and
memory reads, including those outside `Protected`. -/
theorem attached_eq' (pc : s.pc = 0x13c0) (base : s.getReg .x2 = 0x18d0)
    (run : Steps im s 310 424 t) :
    t = profile.res.toState (Fields.suffix0 0x16dc (pay.res.toState (save.res.toState s))) := by
  have r := (save_run' pc base).1
  have q := (pay_run' (s := save.res.toState s) rfl base).1
  have d := Fields.part0 decode_at' (pay.res.toState (save.res.toState s)) rfl
  obtain ⟨ret, reg⟩ := returned rfl d.2
  exact same_end' run (((r.trans q).trans d.1).trans (profile_run' ret (reg.trans base)).1)


theorem attached_frame' (pc : t.pc = 0x13c0) (base : t.getReg .x2 = 0x18d0)
    (run : Steps im t 310 424 u) (x : Word) (hx : Unwritten x) :
    u.getMem x = t.getMem x := by
  let w := save.res.toState t
  let d := pay.res.toState w
  let v := Fields.suffix0 0x16dc d
  have wb : w.getReg .x2 = 0x18d0 := base
  have vb : v.getReg .x2 = 0x18d0 := base
  rw [attached_eq' pc base run]
  refine Eq.trans ?_ ((Fields.frame0 0x16dc d x hx.1).trans
    (Eq.trans (b := w.getMem x) ?_ ?_))
  · change (profile.res.toState v).getMem x = v.getMem x
    apply Result.toState_getMem_frame
    simp only [profile.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl) <;> simp only [Addr.eval, E.eval, vb] <;>
      rintro rfl <;> exact absurd hx.2 (by decide)
  · change (pay.res.toState w).getMem x = w.getMem x
    apply Result.toState_getMem_frame
    simp only [pay.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, wb] <;>
      rintro rfl <;> exact absurd hx.2 (by decide)
  · apply Result.toState_getMem_frame
    simp only [save.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl|rfl) <;> simp only [Addr.eval, E.eval, base] <;>
      rintro rfl <;> exact absurd hx.2 (by decide)


private theorem coordinates (d : MachineState) :
    let v := Fields.suffix0 0x16dc d
    v.getMem 4336 = d.getReg .x16 ∧ v.getMem 4344 = d.getReg .x13 ∧
      v.getMem 4352 = d.getReg .x12 ∧ v.getMem 4328 = d.getMem 4160 &&& 511 ∧
    v.getMem 4320 = packCoords (d.getMem 4160 &&& 511) (d.getReg .x16) (d.getReg .x13) (d.getReg .x12) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩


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

theorem decoded' (pc : t.pc = 0x13c0) (base : t.getReg .x2 = 0x18d0)
    (run : Steps im t 310 424 u) (args : Arguments t a p)
    (pick : Digest.pick mark a = some p) (digest : t.getMem 4160 = a.extractLsb' 0 64) :
    Decoded u p := by
  rw [attached_eq' pc base run]
  have raw : (pay.res.toState (save.res.toState t)).getMem 4160 = t.getMem 4160 := by
    simp only [Result.toState_getMem, Result.toState_getReg, save.res, pay.res,
      memEval, Addr.eval, E.eval, RegFile.get, BinOp.eval, base]
    rfl
  refine decoded_body (a := a) (t := pay.res.toState (save.res.toState t)) base ?_ ?_
  · exact ⟨⟨args.row,args.slot⟩,args.valid,args.token,args.column⟩
  · rw [raw, digest, first_word pick]


end Alias29.U2752.Signer.Scan.Stores

namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.Contest Alias29.SignRetry Alias29.Images
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Scan (Live' after' PaidOnly')
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t u : MachineState} {h : Hash} {n k : ℕ}
  {mark : Mark} {p : Place} {a : BitVec 256} {inv : Invariant} {st : St}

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


/-- The decoder and profile use the scan state, its state pointer and paid count,
and the selected digest's arguments. The invariant for prior visits is unnecessary. -/
theorem Ready.attached' (ready : Ready entry h (2^25 - (n+1)) s) (fuel : n < 2^25)
    (state : s.getReg .x2 = 0x18d0) (slots : (s.getMem 0x18d8).toNat + (k+1) = 26)
    (pick : Digest.pick mark a = some p) (pay : Paying s t (2^25 - (n+1)) a p) :
    ∃ u, Steps im t 310 424 u ∧ AttachedEntry entry h s u n k a p := by
  have base := (pay.keep .x2 (by decide)).trans state
  obtain ⟨u,run,_,pc,ub,row,pair,bit,ix,paid,lo,hi⟩ := Stores.to_attached' pay.pc base
  have raw : t.getMem 4160 = a.extractLsb' 0 64 :=
    (pay.memory _).trans (ready.call.answer a 0 (by decide))
  obtain ⟨low, high⟩ := ready.salt a
  refine ⟨u,run,pc,ub,row.trans pay.row,pair.trans pay.pair,bit.trans pay.bit,?_,?_,
    ⟨lo.trans ((pay.memory _).trans low), hi.trans ((pay.memory _).trans high)⟩,
    Stores.decoded' pay.pc base run pay.args pick raw,
    fun x hx => (Stores.attached_frame' pay.pc base run x hx).trans (pay.memory x)⟩
  · rw [ix, pay.counter, show 2^25 - (n+1) + 1 = 2^25 - n by omega]
  · rw [paid, pay.outside _ (by unfold Outside; decide), BitVec.toNat_add,
      show (1 : Word).toNat = 1 from rfl]
    omega

/-- The actual visit prefix. The paid counter increment cannot wrap,
including when there is no slot left for a retry. -/
theorem Live.attached' (live : Live entry h mark inv (n+1) (k+1) st s)
    (select : Phys.selectPhys mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p) :
    ∃ u, Steps im t 310 424 u ∧ AttachedEntry entry h s u n k a p :=
  live.ready.attached' live.fuel.2 live.target.state live.paid (Phys.selectPhys_some select).1 pay

/-- Only the continuation at 0x1b48 remains for a selected answer.
The scan has already paid one compression for the digest. -/
def AttachedOnly' (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (loop : PaidLoop St (BitVec 256)) : Prop :=
  ∀ n k st s, Live' entry h mark inv (n+1) (k+1) st s →
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    ∀ p, Phys.selectPhys mark st.1 a = some p → 1 ≤ loop.charge n k st a ∧
    ∀ u, AttachedEntry entry h s u n k a p →
      Piece im h (after' entry h mark inv n k (loop.visit n k st a)) u (loop.charge n k st a - 1)

theorem AttachedOnly'.paidOnly {loop : PaidLoop St (BitVec 256)}
    (rest : AttachedOnly' entry h mark inv loop) : PaidOnly' entry h mark inv loop := by
  intro n k st s live i a p select
  obtain ⟨fee, tail⟩ := rest n k st s live p select
  refine ⟨fee, ?_⟩
  intro t pay
  obtain ⟨u, run, hit⟩ := live.1.attached' select pay
  obtain ⟨_, done⟩ := tail u hit
  exact ⟨_, .steps run done⟩


#print axioms Stores.to_attached'
#print axioms Stores.decoded'
#print axioms Ready.attached'
#print axioms Live.attached'
#print axioms AttachedOnly'.paidOnly

end Alias29.U2752.Signer.Scan
