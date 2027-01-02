import SignLogCapMomentSeedLive2752
import SignLogCapMomentClosing2752
import HonestCompressionBlocks
import HashCallPositive

/-! Trace endpoints for the scan transition gap. See PaidCutTrace2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Uniform2752.Digest (Mark)
open SignerLog (image sub)
open Signer.Scan (TFixed)
noncomputable section
set_option autoImplicit false
open Classical

variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark) (g : D → BitVec 256)

theorem callsG_eq_of_runBlocks_eq {T u : ℕ} (le : T ≤ u)
    (eq : runBlocks sub sk ((m, g) : Sample D) u = runBlocks sub sk ((m, g) : Sample D) T) :
    callsG sk m g u = callsG sk m g T := by
  let x : Sample D := (m, g)
  obtain ⟨tail, append⟩ := calls_execute_mono (hashOf x) (sub.image .sign) (entryOf sub sk x) le
  change callsG sk m g T ++ tail = callsG sk m g u at append
  have blocks (n : ℕ) : runBlocks sub sk x n = listBlocks (callsG sk m g n) :=
    (Riscv.execute_compressions (sub.image .sign) (hashOf x) n (entryOf sub sk x)).trans
      (compBlocks_eq_listBlocks (hashOf x) _)
  rw [blocks u, blocks T, ← append, listBlocks_append] at eq
  cases tail with
  | nil => simpa only [List.append_nil] using append.symm
  | cons q rest =>
    rw [listBlocks_cons] at eq
    have pos := Query.blocks_pos q
    omega

/-- A classified prefix is sufficient if it reaches a candidate cut, passes the fuel limit,
or has reached a compression plateau. -/
theorem stepAt_of_classified_endpoint {k : ℕ}
    (suffix : ∀ n j, cutsG sk top m tree0 mark0 g k = some (n, j) →
      ∃ T qs, n < T ∧ callsG sk m g T = callsG sk m g n ++ qs ∧
        (∀ q ∈ qs, q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3 ∨
          q = scanQuery sub sk k ((m, g) : Sample D)) ∧
        ((runOpen sub sk ((m, g) : Sample D) T ∧
          (rdy sk top m tree0 mark0 g (k+1) j (runState sub sk ((m, g) : Sample D) T) ∨
           rdy sk top m tree0 mark0 g (k+1) (j+1) (runState sub sk ((m, g) : Sample D) T))) ∨
         (∀ u, T ≤ u → runBlocks sub sk ((m, g) : Sample D) u =
           runBlocks sub sk ((m, g) : Sample D) T) ∨ CYCLE_LIMIT ≤ T)) :
    StepAt sk top m tree0 mark0 g k := by
  intro n j n' j' cut next q hq
  obtain ⟨T, qs, after, callsAt, tags, endpoint⟩ := suffix n j cut
  let x : Sample D := (m, g)
  have listPrefix {u : ℕ} (le : u ≤ T) : callsG sk m g u <+: callsG sk m g T :=
    calls_execute_mono (hashOf x) (sub.image .sign) (entryOf sub sk x) le
  have mem : q ∈ callsG sk m g T := by
    by_cases le : n' ≤ T
    · exact (listPrefix le).subset hq
    have lt : T < n' := Nat.lt_of_not_ge le
    have room := lt.trans (Cuts.cutAt_spec next).1
    rcases endpoint with ⟨openAt, ready⟩ | stable | past
    · exact (le (Cuts.next_le cut next after room openAt ready)).elim
    · rwa [callsG_eq_of_runBlocks_eq sk m g lt.le (stable n' lt.le)] at hq
    · exact (Nat.not_le_of_gt room past).elim
  rw [callsAt, List.mem_append] at mem
  exact mem.elim Or.inl fun now => Or.inr (tags q now)

/-- Keep the physical chain from a cut to a ready or limit state in the fixed run. -/
theorem stepAt_of_classified_cut_trace {k : ℕ}
    (suffix : ∀ n j, cutsG sk top m tree0 mark0 g k = some (n, j) →
      ∃ qs b o, qs ≠ [] ∧
        (∀ q ∈ qs, q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3 ∨
          q = scanQuery sub sk k ((m, g) : Sample D)) ∧
        TFixed image (hashOf ((m, g) : Sample D))
          (fun t => Cut (rdy sk top m tree0 mark0 g) (k+1) j t ∨
                    Cut (rdy sk top m tree0 mark0 g) (k+1) (j+1) t)
          (runState sub sk ((m, g) : Sample D) n) qs b o) :
    StepAt sk top m tree0 mark0 g k := by
  apply stepAt_of_classified_endpoint sk top m tree0 mark0 g
  intro n j cut
  let x : Sample D := (m, g)
  let h := hashOf x
  let z := entryOf sub sk x
  obtain ⟨qs, _, _, nonempty, tags, run⟩ := suffix n j cut
  obtain ⟨t, len, atCut, path, trace⟩ := fixed_segment_trace run
  have nonzero : len ≠ 0 := by
    intro zero
    rw [zero] at trace
    exact nonempty trace.zero
  have safe : SignerLog.HT3Clear.SafeFetch image (fun _ => False) h z n :=
    fun _ _ _ op => ⟨not_false, op⟩
  obtain ⟨prior, reads⟩ := SignerLog.HT3Clear.transported safe (Cuts.cutAt_spec cut).2.1
  have full := fixed_of_trace_prefix (prior.trans path) (reads.trans trace)
  have openAt : runOpen sub sk x (n+len) := full.2.1
  have state : runState sub sk x (n+len) = t := full.1
  refine ⟨n+len, qs, by omega, full.2.2, tags, ?_⟩
  have rejects (pc : t.pc = 0x136c) : ∀ u, n+len ≤ u →
      runBlocks sub sk x u = runBlocks sub sk x (n+len) := by
    intro u le
    apply runBlocks_eq_at_reject sk x openAt _ le
    rw [state]
    exact pc
  rcases atCut with (ready | ⟨_, pc⟩) | (ready | ⟨_, pc⟩)
  · exact .inl ⟨openAt, .inl (by rw [state]; exact ready)⟩
  · exact .inr (.inl (rejects pc))
  · exact .inl ⟨openAt, .inr (by rw [state]; exact ready)⟩
  · exact .inr (.inl (rejects pc))

#print axioms callsG_eq_of_runBlocks_eq
#print axioms stepAt_of_classified_endpoint
#print axioms stepAt_of_classified_cut_trace
end
end Alias29.U2752.LogCap.Price
