import SignIssueWire2752
import SignSelectedSetup

/-! Fixed-hash issue paths. Only admitted places require a paid continuation. -/
namespace Alias29.U2752.Signer.Issuance
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest.SaltWire
open Uniform2752.Loop (nonce nonce_index baseOf)
open Uniform2752.Digest (Mark Place pick)
open Uniform2752.GiveUp (St)
open Scan (Live savedHistory BeforeSeed FirstResume Counted)
open IssueWire (wire accepts)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

abbrev Stable := {p : Word // Scan.Outside p} → Word
abbrev Extra := Mark → Uniform2752.Loop.History Place → Stable → Prop

def stable (s : MachineState) : Stable := fun p => s.getMem p.val

def ready (z : MachineState) (h : Hash) (P : Extra) (n k : Nat) (s : MachineState) : Prop :=
  ∃ (mark : Mark) (st : St), Live z h mark (savedHistory z h) n k st s ∧
    P mark st.1 (stable s)

def salt (z : MachineState) (h : Hash) (n : Nat) := nonce (baseOf z h) (2^25) n

def Visits (z : MachineState) (h : Hash) (m : Message) (pk : PublicKey) (P : Extra) : Prop :=
  ∀ n k mark st s, Live z h mark (savedHistory z h) (n+1) (k+1) st s →
    P mark st.1 (stable s) →
    let a := h (Alias29.Contest.SaltWire.index z h (2^25 - (n+1)))
    ∀ place, Uniform2752.Digest.select mark st.1 a = some place →
    ∀ u, Scan.Paying s u (2^25 - (n+1)) a place →
      Issued.Path h image True (fun v => ready z h P n k v ∨
        Issued.Issue images2752 wire (accepts h m pk) (salt z h n) a v) u

variable {z s t : MachineState} {h : Hash} {P : Extra} {m : Message} {pk : PublicKey}

theorem reject {post : MachineState → Prop} (pc : s.pc = 0x136c) :
    Issued.Path h image True post s := by
  let u := execInstrBr s (.ADDI .x5 .x0 1)
  have first : fetch image s = some (.base (.ADDI .x5 .x0 1)) :=
    (CodeAt.fetch_at Scan.exit_at 3 _ rfl s pc).trans rfl
  have up : u.pc = 0x1370 := congrArg (· + 4) pc
  have second : fetch image u = some (.base (.ADDI .x10 .x0 1)) :=
    (CodeAt.fetch_at Scan.exit_at 4 _ rfl u up).trans rfl
  have endpc : (Scan.halt s).pc = 0x1374 := congrArg (· + 4) up
  have last : fetch image (Scan.halt s) = some (.base .ECALL) :=
    (CodeAt.fetch_at Scan.exit_at 5 _ rfl _ endpc).trans rfl
  have run : Steps image s 2 2 (Scan.halt s) := .step first rfl (.step second rfl (.refl _))
  exact .steps run (.stop trivial last rfl (fun _ => by change (1 : Word) ≠ 0; decide))

theorem loop (loaded : Uniform2752.Loop.Loaded z m) (visits : Visits z h m pk P) :
    Issued.Loop images2752 wire h (Issued.SplitSalt.ask m) (accepts h m pk)
      (ready z h P) (2^25) 26 := by
  constructor
  · rintro n _ k _ done u ⟨mark, st, live, _⟩
    have := live.fuel.1
    have := live.slot
    omega
  rintro n hn k _ u ⟨mark, st, live, keep⟩
  let i := 2^25 - (n+1)
  let a := h (Alias29.Contest.SaltWire.index z h i)
  have query : Issued.SplitSalt.ask m (salt z h n) = Alias29.Contest.SaltWire.index z h i :=
    nonce_index loaded (by decide : 2^25 ≤ 2^64) h n hn
  have call := live.ready.call
  refine .steps call.prep (.next ⟨salt z h n, ?_, ?_⟩)
  · rw [query]
    exact call.atHash
  rw [query]
  obtain ⟨t, run, pc, f, mem⟩ := live.ready.route live.target a
  refine .steps run ?_
  cases picked : pick mark a with
  | none =>
    have atInc : t.pc = 0x1364 := by rw [pc, DigestGate.nextPC, picked]; rfl
    refine .steps (live.ready.skip (by omega) atInc f) ?_
    by_cases more : 0 < n
    · have eq : stable (Scan.advance t i) = stable u := funext fun p => f.mem p.val p.property
      exact .next (.inl ⟨mark, _, live.more more f, eq.symm ▸ keep⟩)
    · exact reject (show (Scan.advance t i).pc = 0x136c from if_neg (by unfold i; omega))
  | some place =>
    have atJump : t.pc = 0x1360 := by rw [pc, DigestGate.nextPC, picked]; rfl
    refine .steps (Scan.jump atJump) ?_
    obtain ⟨j,d,v,steps,_,_,out⟩ := live.history (Scan.records_saved _ _) picked
      (t := t.setPC 0x1378) rfl (f.setPC _) mem
    refine .steps steps ?_
    rcases out with ⟨_, dest, adv⟩ | ⟨hit, pay⟩
    · have ix : v.getReg .x25 = BitVec.ofNat 64 (2^25 - n) := by
        rw [adv.counter, show 2^25 - (n+1) + 1 = 2^25 - n by omega]
      refine .steps (Scan.restore_steps dest (by omega : 2^25 - n ≤ 2^25) ix
        ((adv.keep .x26 (by decide)).trans live.ready.limit)) ?_
      by_cases more : 0 < n
      · have eq : stable (Scan.tested v (2^25 - n)) = stable u :=
          funext fun p => adv.outside p.val p.property
        exact .next (.inl ⟨mark, _, live.markedNext more ix adv.keep adv.outside, eq.symm ▸ keep⟩)
      · exact reject (show (Scan.tested v (2^25 - n)).pc = 0x136c from if_neg (by omega))
    · exact (visits n k mark st u live keep place hit v pay).bind fun _ result => .next (.inr result)

theorem narrowKeep (d : Narrow.Done s t) (a : Word) (w : Scan.StartupWord a) :
    t.getMem a = s.getMem a := by
  apply d.frame
  rcases w with w | hist | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · unfold Scan.Bitmap.Region at hist
    omega
  · omega

theorem seedResume {mark : Mark} (d : Counted z mark s) (initial : BeforeSeed z z)
    (done : Narrow.Done s t) (h : Hash) :
    FirstResume z h mark (Scan.Seed.done t (h (seed z))) := by
  have pre := (initial.keep d.frame).keep (narrowKeep done)
  have state : t.getReg .x2 = 0x18d0 := (done.regs _ (by decide)).trans d.state
  have ready := Scan.Seed.ready state pre.same h
  obtain ⟨ix,paid⟩ := ready.counters pre.index pre.paid
  refine ⟨ready.pc,ready.state,ix,paid,ready.saved pre.limits,ready.bitmap pre.bitmap,
    ready.table pre.table,ready.tokens ?_⟩
  intro x
  rw [done.frame _ (by split <;> decide)]
  exact d.tokens x


def Kept (P : Extra) (z : MachineState) (h : Hash) (v : MachineState) (mark : Mark) : Prop :=
  ∀ (u : MachineState), (∃ start, Counts.Done start u) →
    (∀ i, 2 ≤ i → i < 824 → SaveTop.Saved (v.setPC 0x1018) u (SaveTop.source v) i) →
    Counted z mark u → (∀ p : Word, 0x58000 ≤ p.toNat → u.getMem p = v.getMem p) →
    ∀ t (w : MachineState), Narrow.Done u t →
      (∀ p : Word, 0x10000 ≤ p.toNat → w.getMem p = t.getMem p) →
      Live z h mark (savedHistory z h) (2^25) 26 ([],fun _ => 0) w →
      P mark [] (stable w)

def Tree (sk : SecretKey) (m : Message) (h : Hash) (P : Extra) : Prop :=
  let z := initialState images2752 .sign (sk,m)
  ∀ u, Entry.Invocation sk m z u →
    Issued.Path h image True (fun v => v.pc = 0x1010 ∧
      (v.getReg .x10 ≠ 0 → ∃ mark, Scan.Chosen z mark v ∧ Kept P z h v mark)) u

variable {sk : SecretKey}

theorem entry (tree : Tree sk m h P) :
    let z := initialState images2752 .sign (sk,m)
    Issued.Path h image True (ready z h P (2^25) 26) z := by
  intro z
  obtain ⟨run, inv⟩ := Entry.start sk m
  refine .steps run ((tree _ inv).bind ?_)
  rintro v ⟨pc, top⟩
  by_cases bad : v.getReg .x10 = 0
  · exact .steps (Entry.miss pc bad) (reject rfl)
  obtain ⟨mark, chosen, keep⟩ := top bad
  obtain ⟨u,_,_,_,_,save,counts,saved,d,high⟩ := chosen.run_counts_high
  obtain ⟨t, narrow, done⟩ := Narrow.run d.pc
  have initial : BeforeSeed z z := BeforeSeed.initial (sk,m)
  have pre := (initial.keep d.frame).keep (narrowKeep done)
  have state : t.getReg .x2 = 0x18d0 := (done.regs _ (by decide)).trans d.state
  have call := Scan.Seed.call done.pc pre.same
  obtain ⟨resume, live⟩ := (seedResume d initial done h).run
  refine .steps (Entry.selected pc bad) (.steps save (.steps narrow (.steps call.prep ?_)))
  refine .hash call.atHash (.steps (Scan.Seed.setup state (h (seed z))) (.steps resume ?_))
  refine .next ⟨mark, _, live, keep u counts saved d high t _ done ?_ live⟩
  intro p hp
  rw [Scan.resumed_mem _ _ _ (by omega)]
  exact (Scan.Seed.ready state pre.same h).high p (by omega)

theorem signing (tree : Tree sk m h P)
    (visits : Visits (initialState images2752 .sign (sk,m)) h m pk P) :
    Issued.Signing images2752 wire h sk m (Issued.SplitSalt.ask m) (accepts h m pk) (2^25) 26 := by
  have reads : (readBuffer (initialState images2752 .sign (sk,m)) 0 32,
      readBuffer (initialState images2752 .sign (sk,m)) 48 32) = (sk,m) :=
    (Entry.initial sk m).inputs
  obtain ⟨key, msg⟩ := Prod.mk.inj reads
  exact ⟨_, entry tree, loop (Alias29.Images.StartupGuard.inputs key msg).message visits⟩

def Paths : Prop :=
  ∀ h sk m pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk →
    ∃ P, Tree sk m h P ∧ Visits (initialState images2752 .sign (sk,m)) h m pk P

theorem issue (paths : Paths) (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey)
    (key : (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk) :
    Issued.Signing images2752 wire h sk m (Issued.SplitSalt.ask m) (accepts h m pk) (2^25) 26 := by
  obtain ⟨_, tree, visits⟩ := paths h sk m pk key
  exact signing tree visits

theorem agreement (paths : Paths) (cycles : images2752.VerificationCycles 502029) :
    ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey) (buf : Bytes 2752),
      (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (images2752.run .sign (sk,m))).output = some buf →
      (evalWithAnswerFn h (images2752.run .verify (m,pk,buf))).output.isSome = true :=
  Issued.verify_sign wire Issued.SplitSalt.ask accepts (issue paths) IssueWire.verify cycles (by decide)

end
end Alias29.U2752.Signer.Issuance
