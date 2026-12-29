import SignIssuePaths2752
import SignLogPaid2752

/-! The issue loop of `SignIssuePaths2752` (`Signer.Issuance.loop`) on the failure-log signer
`SignerLog.image`, the sign image of `images2752` since the 29 Dec split
(`docs/reduction/VacuityAudit10_2752.md` §2.2).

* `wire`, `accepts`, `verify`: `Signer.IssueWire` on `images2752` (the same split-salt wire; the
  verifier image is unchanged).
* `ready'`, `Visits'`: `Signer.Issuance.ready` and `Visits` with `Live'` (the capped `Live` of
  `SignLogCapLive2752` and the log invariant `LogInv`), `select'` in place of `select`, and paths
  of `SignerLog.image`.
* `reject`: the shared reject at `0x136c` on `SignerLog.image` as an `Issued.Path`.
* `loop'`: `Issued.Loop images2752 wire h (SplitSalt.ask m) (accepts h m pk) (ready' z h P)
  (2^25) 15` from the loader and `Visits'`: fuel `2^25` absolute indices and the capped image's
  15 paid slots. The scan call, route, skip and jump are `SignLogRoute2752.call`/`route`,
  `SignLogSkip2752.skip'`/`jump'`; the history test is `live_history'`, its miss branch
  `restore_steps'` with `Cap.Live.markedNext`. A skip or a history miss whose next index has
  reached the cap ends in the shared reject (`Cap.Live.stop`, `Cap.Live.markedStop`). `LogInv` is kept on
  every non-paid successor because the log words are `Outside`.
* `signing'`: `Issued.Signing images2752 …` from `loop'` and an entry path into `ready'`.

Named inputs: `Visits'` (the paid continuation from `Paying` to the next live state or an
`Issue`), `entry` (the startup from the initial state to the first live scan, with the empty
log) and `loaded` (the loader facts of the initial state, `Uniform2752.Loop.Loaded`). They are the inputs of `Signer.Issuance.signing` restated on `SignerLog.image`; `Visits'`
holds vacuously when `P` is `False`, and is the paid-path statement otherwise, so no condition
is added that the legacy pair did not already carry. -/

namespace Alias29.U2752.SignerLog.Issuance
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire
open Uniform2752.Loop (nonce nonce_index baseOf)
open Uniform2752.Digest (Mark Place pick)
open Uniform2752.GiveUp (St)
open Alias29.U2752.Signer.Scan (savedHistory Paying)
open Alias29.U2752.SignerLog.Cap (Live bound limitOf)
open Alias29.U2752.Signer.Issuance (Stable Extra stable salt)
open Alias29.U2752.SignerLog.History (im select')
open Alias29.U2752.SignerLog.Keys (LogInv)
open Alias29.U2752.SignerLog.Scan (Live')
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

/-- The split-salt wire of `Signer.IssueWire`, at `images2752`. -/
def wire : Issued.Wire images2752.sizes.signature Salt Signer.IssueWire.Body :=
  Issued.SplitSalt.wire Signer.IssueWire.layout Issued.SplitSalt.raw

/-- `Signer.IssueWire.accepts` at `images2752`. -/
def accepts (h : Hash) (m : Message) (pk : PublicKey) (b : Signer.IssueWire.Body)
    (digest : BitVec 256) : Prop :=
  Issued.Path h (images2752.image .verify) False (fun x =>
    Issued.QueryAt (images2752.image .verify) (Issued.SplitSalt.ask m b.1) x ∧
    Issued.Path h (images2752.image .verify) False (Issued.Halt (images2752.image .verify))
      (writeHash x digest)) (initialState images2752 .verify (m, pk, wire.pack b))

theorem verify (h : Hash) (m : Message) (pk : PublicKey) :
    Issued.Verify images2752 wire h m pk (Issued.SplitSalt.ask m) (accepts h m pk) := by
  intro buf b parsed ok
  have packed : wire.pack b = buf :=
    (Issued.SplitSalt.raw_exact Signer.IssueWire.layout buf b).mp parsed
  have salt : wire.salt buf = b.1 :=
    Issued.SplitSalt.read_parsed Signer.IssueWire.layout Issued.SplitSalt.raw parsed
  unfold accepts at ok
  rw [packed, ← salt] at ok
  exact ok

/-- A live scan state of the log image whose stable words satisfy `P`. -/
def ready' (z : MachineState) (h : Hash) (P : Extra) (n k : Nat) (s : MachineState) : Prop :=
  ∃ (mark : Mark) (st : St), Live' z h mark (savedHistory z h) n k st s ∧
    P mark st.1 (stable s)

/-- The paid continuation on the log image: from `Paying` to the next live state or an issue. -/
def Visits' (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (P : Extra) : Prop :=
  ∀ n k mark st s, Live' z h mark (savedHistory z h) (n+1) (k+1) st s →
    P mark st.1 (stable s) →
    let a := h (Alias29.Contest.SaltWire.index z h (2^25 - (n+1)))
    ∀ place, select' mark st.1 a = some place →
    ∀ u, Paying s u (2^25 - (n+1)) a place →
      Issued.Path h im True (fun v => ready' z h P n k v ∨
        Issued.Issue images2752 wire (accepts h m pk) (salt z h n) a v) u

variable {z s t : MachineState} {h : Hash} {P : Extra} {m : Message} {pk : PublicKey}

/-- The shared reject at `0x136c` on the log image. -/
theorem reject {post : MachineState → Prop} (pc : s.pc = 0x136c) :
    Issued.Path h im True post s := by
  let u := execInstrBr s (.ADDI .x5 .x0 1)
  have first : fetch im s = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at Alias29.U2752.SignerLog.Scan.exit_at' 3 _ rfl s pc).trans rfl
  have up : u.pc = 0x1370 := congrArg (· + 4) pc
  have second : fetch im u = some (.base (.ADDI .x10 .x0 1)) :=
    (CodeAt.fetch_at Alias29.U2752.SignerLog.Scan.exit_at' 4 _ rfl u up).trans rfl
  have endpc : (Alias29.U2752.Signer.Scan.halt s).pc = 0x1374 := congrArg (· + 4) up
  have last : fetch im (Alias29.U2752.Signer.Scan.halt s) = some (.base .ECALL) :=
    (CodeAt.fetch_at Alias29.U2752.SignerLog.Scan.exit_at' 5 _ rfl _ endpc).trans rfl
  have run : Steps im s 2 2 (Alias29.U2752.Signer.Scan.halt s) :=
    .step first rfl (.step second rfl (.refl _))
  exact .steps run (.stop trivial last rfl (fun _ => by change (1 : Word) ≠ 0; decide))

/-- **The issue loop on the log image.** -/
theorem loop' (loaded : Uniform2752.Loop.Loaded z m) (visits : Visits' z h m pk P) :
    Issued.Loop images2752 wire h (Issued.SplitSalt.ask m) (accepts h m pk)
      (ready' z h P) (2^25) 15 := by
  constructor
  · rintro n _ k _ done u ⟨mark, st, ⟨live, _⟩, _⟩
    have := live.fuel.1
    have := live.slot
    omega
  rintro n hn k _ u ⟨mark, st, ⟨live, log⟩, keep⟩
  let i := 2^25 - (n+1)
  let a := h (Alias29.Contest.SaltWire.index z h i)
  have query : Issued.SplitSalt.ask m (salt z h n) = Alias29.Contest.SaltWire.index z h i :=
    nonce_index loaded (by decide : 2^25 ≤ 2^64) h n hn
  have call := Alias29.U2752.Signer.Scan.Log.call live.ready
  refine .steps call.prep (.next ⟨salt z h n, ?_, ?_⟩)
  · rw [query]
    exact call.atHash
  rw [query]
  obtain ⟨t, run, pc, f, mem⟩ := Alias29.U2752.Signer.Scan.Log.route live.ready live.target a
  refine .steps run ?_
  cases picked : pick mark a with
  | none =>
    have atInc : t.pc = 0x1364 := by rw [pc, DigestGate.nextPC, picked]; rfl
    refine .steps (Alias29.U2752.SignerLog.Scan.skip' live.ready (by omega) atInc f) ?_
    by_cases more : 2^25 - n < bound (15 - (k+1))
    · have eq : stable (Alias29.U2752.SignerLog.Cap.advance t i) = stable u :=
        funext fun p => f.mem p.val p.property
      have logt : LogInv st.1 (Alias29.U2752.SignerLog.Cap.advance t i) :=
        Alias29.U2752.SignerLog.Keys.LogInv.frame log (fun j hj => by
          change t.getMem _ = _
          exact f.mem _ (Alias29.U2752.SignerLog.Scan.log_outside j hj))
      exact .next (.inl ⟨mark, _, ⟨live.more more f, logt⟩, eq.symm ▸ keep⟩)
    · exact reject (live.stop more f)
  | some place =>
    have atJump : t.pc = 0x1360 := by rw [pc, DigestGate.nextPC, picked]; rfl
    refine .steps (Alias29.U2752.SignerLog.Scan.jump' atJump) ?_
    obtain ⟨j, d, v, steps, _, _, out⟩ :=
      Alias29.U2752.SignerLog.Scan.live_history' live
        (Alias29.U2752.Signer.Scan.records_saved _ _) log picked
        (t := t.setPC 0x1378) rfl (f.setPC _) mem
    refine .steps steps ?_
    rcases out with ⟨_, dest, adv⟩ | ⟨hit, pay⟩
    · have ix : v.getReg .x25 = BitVec.ofNat 64 (2^25 - n) := by
        rw [adv.counter, show 2^25 - (n+1) + 1 = 2^25 - n by omega]
      refine .steps (Alias29.U2752.SignerLog.Scan.restore_steps' dest
        (by omega : 2^25 - n ≤ 2^25) (Alias29.U2752.SignerLog.Cap.bound_le _) ix
        ((adv.keep .x26 (by decide)).trans live.ready.limit)) ?_
      by_cases more : 2^25 - n < bound (15 - (k+1))
      · have eq : stable (Alias29.U2752.SignerLog.Cap.tested v (2^25 - n) (limitOf u)) = stable u :=
          funext fun p => adv.outside p.val p.property
        have logt : LogInv st.1 (Alias29.U2752.SignerLog.Cap.tested v (2^25 - n) (limitOf u)) :=
          Alias29.U2752.SignerLog.Keys.LogInv.frame log (fun j hj => by
            change v.getMem _ = _
            exact adv.outside _ (Alias29.U2752.SignerLog.Scan.log_outside j hj))
        exact .next (.inl ⟨mark, _,
          ⟨live.markedNext more ix adv.keep adv.outside, logt⟩, eq.symm ▸ keep⟩)
      · exact reject (live.markedStop more v)
    · exact (visits n k mark st u ⟨live, log⟩ keep place hit v pay).bind
        fun _ result => .next (.inr result)

/-- `Issued.Signing images2752` from an entry path into the first live scan and `Visits'`. -/
theorem signing' {sk : SecretKey}
    (entry : Issued.Path h im True
      (ready' (initialState images2752 .sign (sk,m)) h P (2^25) 15)
      (initialState images2752 .sign (sk,m)))
    (loaded : Uniform2752.Loop.Loaded (initialState images2752 .sign (sk,m)) m)
    (visits : Visits' (initialState images2752 .sign (sk,m)) h m pk P) :
    Issued.Signing images2752 wire h sk m (Issued.SplitSalt.ask m) (accepts h m pk) (2^25) 15 :=
  ⟨_, entry, loop' loaded visits⟩

#print axioms verify
#print axioms reject
#print axioms loop'
#print axioms signing'

end
end Alias29.U2752.SignerLog.Issuance
