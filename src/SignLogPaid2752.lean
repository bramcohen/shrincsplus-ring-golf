import SignLogStep2752
import SignHistoryPath
import SignGateCost

/-!
The marked answers and the cost bound on `SignerLog.image`, for the redesign's loop `bridgePhys`
(`docs/reduction/SignerRowsCover2752.md` §8).

* `restore_at'`, `restore_steps'`: main's shared restore at `0x1220` (idx 136–141, clear) and its
  budget test on `im`.
* `markedSkip'`: main's `Live.markedSkip` with `Live'`. After a history rejection the restore
  reaches the next live state, keeping `LogInv`, or rejects on the last digest. `Live.markedNext`
  names no image and is reused.
* `PaidOnly'`: main's `PaidOnly` with `Live'`, `after'`, `selectPhys` and `Piece im`. It is the
  work from `Paying` and stays a named hypothesis, as on main.
* `PaidOnly'.marked`: main's `PaidOnly.marked`. `Records`, `PaidOnly'` and the loader give
  `Marked'`, by `live_history'` and `markedSkip'`.
* `LocalPaths'`, `LocalPaths'.bound`: main's `LocalPaths.bound`. A startup `Piece` into `Live'` and
  `Marked'` bound the compressions of the redesign image by `count` of `bridgePhys`.
* `logInv_nil`, `front'`: the empty history's log invariant is a zero count word at `LOG`. So main's
  startup `Piece` into `Live` with that word zero gives the startup `Piece` into `Live'`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece count)
open Uniform2752 Uniform2752.GiveUp
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Digest (Mark Place pick)
open Alias29.U2752.Signer.Scan (Ready Frame reply advance Live Invariant Outside restoreCode
  restore restored tested Records Paying)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Keys (LogInv)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {n k : Nat} {st : St}

theorem restore_at' : CodeAt im 0x1220 restoreCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem restore_steps' {j : Nat} (pc : s.pc = 0x1220) (bound : j ≤ 2^25)
    (ix : s.getReg .x25 = BitVec.ofNat 64 j) (limit : s.getReg .x26 = 2^25) :
    Steps im s 7 7 (tested s j) := by
  have run : Steps im s 6 6 (restored s) := symRun_sound restore restore_at' s pc True.intro
  let v := restored s
  have vp : v.pc = 0x1368 := rfl
  have op : fetch im v = some (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) :=
    (CodeAt.fetch_at exit_at' 2 _ rfl v vp).trans rfl
  have lt : (v.getReg .x25).ult (v.getReg .x26) = true ↔ j < 2^25 := by
    change (s.getReg .x25).ult (s.getReg .x26) = true ↔ _
    rw [BitVec.ult, decide_eq_true_eq, ix, limit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64)]
    rfl
  have step : ordinaryStep v (.base (.BLTU .x25 .x26 (BitVec.ofInt 13 (-304)))) =
      some (tested s j) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, lt, vp, tested]
    split <;> rfl
  exact run.trans (.step op step (.refl _))

/-- **`Live.markedSkip` on the redesign image.** -/
theorem markedSkip' (l' : Live' entry h mark inv (n+1) (k+1) st s)
    (pc : t.pc = 0x1220) (ix : t.getReg .x25 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ r ∈ [.x2,.x3,.x4,.x8,.x9,.x26,.x27,.x31], t.getReg r = s.getReg r)
    (mem : ∀ p, Alias29.U2752.Signer.Scan.Outside p → t.getMem p = s.getMem p) :
    Piece im h (after' entry h mark inv n k
      (.skip (st.1, Function.update st.2 (Refresh.pos (2^25) n)
        (h (SaltWire.index entry h (2^25 - (n+1))))))) t 0 := by
  have l := l'.1
  have run := restore_steps' pc (Nat.sub_le _ _) ix ((keep _ (by decide)).trans l.ready.limit)
  by_cases more : 0 < n
  · have logt : LogInv st.1 (tested t (2^25 - n)) :=
      Alias29.U2752.SignerLog.Keys.LogInv.frame l'.2 (fun j hj => by
        change t.getMem _ = _
        exact mem _ (log_outside j hj))
    exact ⟨_,.steps run (.next ⟨l.markedNext more ix keep mem, logt⟩)⟩
  · have last : (tested t (2^25 - n)).pc = 0x136c := if_neg (by omega)
    refine ⟨10, .steps (o := 3) run ?_⟩
    exact (reject' (h := h) last).bind (b' := 0) (o' := 0) (fun _ no => no.elim)

/-- Main's `PaidOnly` on the redesign image. -/
def PaidOnly' (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (p : PaidLoop St (BitVec 256)) : Prop :=
  ∀ n k st s, Live' entry h mark inv (n+1) (k+1) st s →
    let i := 2^25 - (n+1)
    let a := h (SaltWire.index entry h i)
    ∀ place, Phys.selectPhys mark st.1 a = some place → 1 ≤ p.charge n k st a ∧
    ∀ t, Paying s t i a place →
      Piece im h (after' entry h mark inv n k (p.visit n k st a)) t (p.charge n k st a - 1)

variable {Out : Type} {m : Message} {T : Tariff}
  {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- **`PaidOnly.marked` on the redesign image.** -/
theorem PaidOnly'.marked
    (paid : PaidOnly' entry h mark inv (Phys.bridgePhys T mark visit m entry (SaltWire.hide entry h)))
    (record : Records inv) (loaded : Loop.Loaded entry m) (fee : T.skip = 1) :
    Marked' entry h mark inv (Phys.bridgePhys T mark visit m entry (SaltWire.hide entry h)) := by
  intro n k st s l' a place picked
  have l := l'.1
  have fuel := l.fuel.2
  have skip := Phys.bridgePhys_skip loaded T mark visit (SaltWire.hide entry h)
    (n := n) (by omega) k st a
  constructor
  · cases sel : Phys.selectPhys mark st.1 a with
    | none => rw [(skip sel).1, fee]
    | some p => exact (paid n k st s l' p sel).1
  intro t pc frame mem
  obtain ⟨j,d,u,run,_,_,out⟩ := live_history' l record l'.2 picked pc frame mem
  rcases out with ⟨miss,dest,adv⟩ | ⟨hit,pay⟩
  · obtain ⟨cost,decision⟩ := skip miss
    rw [decision, cost, fee]
    have ix : u.getReg .x25 = BitVec.ofNat 64 (2^25 - n) := by
      rw [adv.counter, show 2^25 - (n+1) + 1 = 2^25 - n by omega]
    obtain ⟨o,endRun⟩ := markedSkip' l' dest ix adv.keep adv.outside
    exact ⟨_, .steps run endRun⟩
  · obtain ⟨o,endRun⟩ := (paid n k st s l' place hit).2 u pay
    exact ⟨_, .steps run endRun⟩

private theorem close' (p : PaidLoop St (BitVec 256))
    (step : ∀ n k st s, Live' entry h mark inv (n+1) (k+1) st s →
      let a := h (SaltWire.index entry h (2^25 - (n+1)))
      Piece im h (after' entry h mark inv n k (p.visit n k st a)) s (p.charge n k st a))
    (l : Live' entry h mark inv n k st s)
    (tape : Fin n → BitVec 256)
    (read : ∀ j, tape j = h (SaltWire.index entry h (2^25 - n + j.val))) :
    Piece im h (fun _ => False) s (p.blocks n k st tape) := by
  induction n generalizing k s st with
  | zero => exact (Nat.lt_irrefl _ l.1.fuel.1).elim
  | succ n ih =>
    cases k with
    | zero => exact (Nat.lt_irrefl _ l.1.slot).elim
    | succ k =>
      have head := step n k st s l
      have upper := l.1.fuel.2
      have first : tape 0 = h (SaltWire.index entry h (2^25 - (n+1))) := read 0
      have more (j : Fin n) : tape j.succ = h (SaltWire.index entry h (2^25 - n + j.val)) := by
        rw [read, Fin.val_succ, show 2^25 - (n+1) + (j.val+1) = 2^25 - n + j.val by omega]
      dsimp only at head
      rw [← first] at head
      rw [PaidLoop.blocks]
      refine head.bind ?_
      intro t next
      change after' entry h mark inv n k (p.visit n k st (tape 0)) t at next
      cases d : p.visit n k st (tape 0) with
      | issue => rw [d] at next; exact False.elim next
      | skip y => rw [d] at next; exact ih next _ more
      | retry y => rw [d] at next; exact ih next _ more

/-- Main's `LocalPaths` on the redesign image, for `bridgePhys`. -/
def LocalPaths' (entry : MachineState) (h : Hash) (m : Message) (T : Tariff) (mark : Mark)
    (visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)) : Prop :=
  let p := Phys.bridgePhys T mark visit m entry (SaltWire.hide entry h)
  ∃ inv, Piece im h (Live' entry h mark inv (2^25) 26 p.start) entry T.setup ∧
    Marked' entry h mark inv p

/-- **`LocalPaths.bound` on the redesign image.** -/
theorem LocalPaths'.bound (paths : LocalPaths' entry h m T mark visit) (msg : Loop.Loaded entry m)
    (fee : T.skip = 1) (fuel : Nat) :
    (evalWithAnswerFn h (Riscv.execute im fuel entry)).compressions ≤
      count entry h (2^25) 26 (Phys.bridgePhys T mark visit m entry (SaltWire.hide entry h)) := by
  obtain ⟨inv,front,rest⟩ := paths
  let p := Phys.bridgePhys T mark visit m entry (SaltWire.hide entry h)
  let tape (j : Fin (2^25)) := h (SaltWire.index entry h j.val)
  have run : Piece im h (fun _ => False) entry
      (T.setup + p.blocks (2^25) 26 p.start tape) := by
    refine front.bind ?_
    intro t live
    exact close' p (fun _ _ _ _ l => step' l msg fee rest) live tape
      (by intro j; rw [Nat.sub_self,Nat.zero_add])
  obtain ⟨_,path⟩ := run
  exact (path.sound fuel).1

/-- The empty history's log invariant is a zero count. -/
theorem logInv_nil (zero : s.getMem Alias29.U2752.SignerLog.Log.LOG = 0) : LogInv [] s :=
  ⟨by simp [Alias29.U2752.SignerLog.Keys.keys],
    by simp [Alias29.U2752.SignerLog.Log.count, zero, Alias29.U2752.SignerLog.Keys.keys],
    fun i hi => absurd hi (by simp [Alias29.U2752.SignerLog.Keys.keys])⟩

/-- **The startup into `Live'`.** -/
theorem front' {b : Nat} (nil : st.1 = [])
    (front : Piece im h (fun t => Live entry h mark inv n k st t ∧
      t.getMem Alias29.U2752.SignerLog.Log.LOG = 0) entry b) :
    Piece im h (Live' entry h mark inv n k st) entry b := by
  have r := front.bind (c := 0) (fun t ht => ⟨0, .next (show Live' entry h mark inv n k st t from
    ⟨ht.1, by rw [nil]; exact logInv_nil ht.2⟩)⟩)
  simpa using r

#print axioms restore_steps'
#print axioms logInv_nil
#print axioms front'
#print axioms markedSkip'
#print axioms PaidOnly'.marked
#print axioms LocalPaths'.bound

end Alias29.U2752.SignerLog.Scan
