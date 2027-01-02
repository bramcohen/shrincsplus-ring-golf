import SignLogCapMomentCutClass2752
import HonestSaltWire

/-! # The scan coordinate is unread before a live cut (`hunread` of `cut_hinv`)

See docs/reduction/SignLogScanUnread2752.md (g6r7), section "Run lemma needed after this change".
Fix a table `g`. `Q k` is the scan query of cut `k`.

* `before_cut`: from the entry gap `hentry` and the transition gap `hstep`, every call of the run
  through cut `k` is an earlier scan query, the seed, or has first word other than `3`
  (`Before` at `k`).
* `hunread_of_gaps`: at a live cut `i`, `Q i` is not called within `cutT i` steps.

The two gaps are statements about the image and are taken as given.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
noncomputable section
set_option autoImplicit false
open Classical

variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark) (g : D → BitVec 256)

/-- The calls of the first `n` steps at table `g`. -/
abbrev callsG (n : ℕ) : List Query :=
  Uniform2752.Asked.calls (hashOf ((m, g) : Sample D))
    (Riscv.execute (sub.image .sign) n (entryOf sub sk ((m, g) : Sample D)))

/-- The seed reply at table `g`. -/
abbrev seedG : BitVec 256 := hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m))

theorem scanQuery_eq_stream (i : ℕ) :
    scanQuery sub sk i ((m, g) : Sample D) =
      SaltWire.stream (zM sk m) (seedG sk m g) (BitVec.ofNat 64 i) := rfl

/-- **Entry gap** (image input): before cut `0`, every call is the seed or has first word
other than `3`. -/
def EntryGap : Prop :=
  ∀ n j, cutsG sk top m tree0 mark0 g 0 = some (n, j) →
    ∀ q ∈ callsG sk m g n, q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3

/-- The first ready cut lies within any classified prefix ending in an open ready state. -/
theorem entryGap_of_ready_prefix (T : ℕ) (room : T < CYCLE_LIMIT)
    (openAt : runOpen sub sk ((m, g) : Sample D) T)
    (ready : rdy sk top m tree0 mark0 g 0 0 (runState sub sk ((m, g) : Sample D) T))
    (tags : ∀ q ∈ callsG sk m g T,
      q = SaltWire.seed (zM sk m) ∨ unpackWord q.2 0 ≠ 3) :
    EntryGap sk top m tree0 mark0 g := by
  intro n j hcut q hq
  have found : ∃ t, t < CYCLE_LIMIT ∧ runOpen sub sk ((m, g) : Sample D) t ∧
      rdy sk top m tree0 mark0 g 0 0 (runState sub sk ((m, g) : Sample D) t) :=
    ⟨T, room, openAt, ready⟩
  unfold cutsG Cuts.cutAt at hcut
  rw [dif_pos found] at hcut
  have time : Nat.find found = n := congrArg Prod.fst (Option.some.inj hcut)
  have le : n ≤ T := by
    rw [← time]
    exact Nat.find_min' found ⟨room, openAt, ready⟩
  have callPrefix := calls_execute_mono (hashOf ((m, g) : Sample D)) (sub.image .sign)
    (entryOf sub sk ((m, g) : Sample D)) le
  exact tags q (callPrefix.subset hq)

/-- New calls between cuts `k` and `k+1` are the seed, have first word other than `3`,
or are the scan query of cut `k`. -/
def StepAt (k : ℕ) : Prop :=
  ∀ n j n' j', cutsG sk top m tree0 mark0 g k = some (n, j) →
    cutsG sk top m tree0 mark0 g (k + 1) = some (n', j') →
    ∀ q ∈ callsG sk m g n', q ∈ callsG sk m g n ∨ q = SaltWire.seed (zM sk m) ∨
      unpackWord q.2 0 ≠ 3 ∨ q = scanQuery sub sk k ((m, g) : Sample D)

/-- The transition gap at every reached pair of cuts. -/
def StepGap : Prop :=
  ∀ k, StepAt sk top m tree0 mark0 g k

/-- A call before scan `n`: an earlier scan query, the seed, or first word other than `3`
(the `BeforeScan` of SignerPhysicalCalls2752.md §1). -/
def Before (z : MachineState) (a : BitVec 256) (n : ℕ) (q : Query) : Prop :=
  (∃ k < n, q = SaltWire.stream z a (BitVec.ofNat 64 k)) ∨ q = SaltWire.seed z ∨ unpackWord q.2 0 ≠ 3

theorem before_mono {z : MachineState} {a : BitVec 256} {n n' : ℕ} (hn : n ≤ n') {q : Query}
    (h : Before z a n q) : Before z a n' q := by
  rcases h with ⟨k, hk, e⟩ | hs | hw
  · exact Or.inl ⟨k, lt_of_lt_of_le hk hn, e⟩
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr hw)

/-- For `n < 2^25` the scan query `n` is not before scan `n`. -/
theorem scan_not_before' (z : MachineState) (a : BitVec 256) {n : ℕ} (hn : n < 2^25) :
    ¬ Before z a n (SaltWire.stream z a (BitVec.ofNat 64 n)) := by
  rintro (⟨k, hk, heq⟩ | hseed | hword)
  · have hinj := SaltWire.stream_injective (fuel := 2^25) (by decide) z a
      (a₁ := ⟨n, hn⟩) (a₂ := ⟨k, hk.trans hn⟩) heq
    have : n = k := congrArg Fin.val hinj
    omega
  · rw [SaltWire.stream_eq] at hseed
    exact SaltWire.seed_ne z _ hseed
  · apply hword
    rw [SaltWire.stream_eq]
    unfold SaltWire.message SaltWire.block
    exact ShrincsGolfCandidate.S2795.Wire.query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)

variable {sk top m tree0 mark0 g}

theorem before_cut_through {i : ℕ} (hentry : EntryGap sk top m tree0 mark0 g)
    (hstep : ∀ k < i, StepAt sk top m tree0 mark0 g k) :
    ∀ k ≤ i, ∀ n j, cutsG sk top m tree0 mark0 g k = some (n, j) →
      ∀ q ∈ callsG sk m g n, Before (zM sk m) (seedG sk m g) k q := by
  intro k
  induction k with
  | zero =>
    intro _ n j e q hq
    exact Or.inr (hentry n j e q hq)
  | succ k ih =>
    intro hk n' j' e' q hq
    obtain ⟨n, j, e, _⟩ := Cuts.cutAt_pred e'
    rcases hstep k hk n j n' j' e e' q hq with old | hs | hw | hQ
    · exact before_mono (Nat.le_succ k) (ih (Nat.le_of_succ_le hk) n j e q old)
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr hw)
    · exact Or.inl ⟨k, Nat.lt_succ_self k, hQ⟩

theorem before_cut (hentry : EntryGap sk top m tree0 mark0 g) (hstep : StepGap sk top m tree0 mark0 g) :
    ∀ k n j, cutsG sk top m tree0 mark0 g k = some (n, j) →
      ∀ q ∈ callsG sk m g n, Before (zM sk m) (seedG sk m g) k q :=
  fun k => before_cut_through hentry (fun l _ => hstep l) k le_rfl

/-- Unreadness at cut `i` uses only transitions strictly before `i`. -/
theorem hunread_of_prefix_gaps {i : ℕ} {j : Level}
    (hentry : EntryGap sk top m tree0 mark0 g) (hstep : ∀ k < i, StepAt sk top m tree0 mark0 g k)
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j) :
    scanQuery sub sk i ((m, g) : Sample D) ∉ callsG sk m g (cutT sk top m tree0 mark0 i g) := by
  have st := Cuts.segment_status (L := CYCLE_LIMIT) (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top))
    (runOpen sub sk) (runState sub sk) ((m, g) : Sample D) i j hl
  obtain ⟨n, e, _, hb⟩ := Cuts.status_some st
  have hi : i < 2^25 := by omega
  have hT : cutT sk top m tree0 mark0 i g = n := by
    unfold cutT Cuts.timeL
    rw [e]
  rw [hT, scanQuery_eq_stream]
  exact fun hq => scan_not_before' _ _ hi (before_cut_through hentry hstep i le_rfl n j.val e _ hq)

/-- Unreadness at a live cut, from the global entry and transition gaps. -/
theorem hunread_of_gaps (hentry : EntryGap sk top m tree0 mark0 g) (hstep : StepGap sk top m tree0 mark0 g)
    {i : ℕ} {j : Level}
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j) :
    scanQuery sub sk i ((m, g) : Sample D) ∉ callsG sk m g (cutT sk top m tree0 mark0 i g) :=
  hunread_of_prefix_gaps hentry (fun k _ => hstep k) hl

#print axioms entryGap_of_ready_prefix
#print axioms scan_not_before'
#print axioms before_cut_through
#print axioms before_cut
#print axioms hunread_of_prefix_gaps
#print axioms hunread_of_gaps

end
end Alias29.U2752.LogCap.Price
