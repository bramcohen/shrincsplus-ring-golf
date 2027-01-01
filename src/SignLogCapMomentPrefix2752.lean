import SignLogCapMomentTraceData2752
import SignLogCapMomentReach2752
import SignLogCapMomentReplay2752
import SignLogCapPaidWitness2752
import SignLogCapVisit2752
import SignLogCapInstalled2752

/-! # The shared prefix of a scan (CERT.3.2.7, `hshared_kind`)

See docs/reduction/SignLogCapMomentTrace2752.md, section "Shared prefix".

* `StageEnd`, `Stop`: the entry of the row after a layer, and the stops of a stratum.
* `prefix_segment`: from a ready state, a fixed-hash segment to a stop of stratum `s` with at most
  `1 + sharedPrefixBlocks s` blocks (scan, launch, then the rows down to layer `s`).
* `prefTime`, `prefBlocks`, `prefCost`, `tailCost`: the pinned prefix end and the two costs.
* `shared_prefix`: at a live cut, `fee (i+1) ≤ fee i + 1 + prefCost + tailCost` and
  `prefCost ≤ sharedPrefixBlocks s`.
* `kind_shared_lt`, `shared_kind_at`: a shared selector kind has stratum below `3`, and is
  `.shared (stratAt i) w` at the sample's own data.
* `hshared_kind_concrete`: `hshared_kind` of `replay_of_unread` on `msgTrace`, given the class
  data agree with the sample (`hmark`, `hfs`, `hq`) and the class fee (`hb`).
* `hshared_kind_keyed`: the same with `tree`, `mark` keyed by the message (CERT.3.2.K), so
  `hmark` holds by `rfl`.

Input taken as given: `parts`, the counted rows of the 7.7 witness for each sample.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (Request Following Ring)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Classical

/-! ### Stage ends and the prefix segment -/

section Segment

/-- The layer at which the fresh tail of stratum `s` starts. -/
def layerOfNat : ℕ → Layer
  | 0 => .ht0
  | 1 => .ht1
  | _ => .ht2

def layerOf (s : Fin 3) : Layer := layerOfNat s.val

/-- The entry of the row after layer `l` in the paid chain of scan `i` at level `j`. -/
def StageEnd (z tree : MachineState) (h : Hash) (mark : Mark) (i j : ℕ) (l : Layer)
    (v : MachineState) : Prop :=
  ∃ (fs : History Place) (old d : MachineState) (p : Place), LogCap.ScanAt z tree h mark fs i j old ∧
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p ∧
    Following extra old d p (2^25-(i+1)) (26-(j+1)) l v ∧ Tables v

/-- The stops of stratum `s`: its fresh-tail entry or the next cut. -/
def Stop (z tree : MachineState) (h : Hash) (mark : Mark) (i j : ℕ) (s : Fin 3)
    (v : MachineState) : Prop :=
  StageEnd z tree h mark i j (layerOf s) v ∨ LogCap.Cut (LogCap.Ready z tree h mark) (i+1) j v ∨
    LogCap.Cut (LogCap.Ready z tree h mark) (i+1) (j+1) v

variable {z tree : MachineState} {h : Hash} {mark : Mark} {i j : ℕ}

theorem post_mono {im : Image} {P Q : MachineState → Prop} {v : MachineState} {b o : ℕ}
    (run : FixedSegment im h P v b o) (imp : ∀ u, P u → Q u) : FixedSegment im h Q v b o := by
  have r := run.bind (final := Q) (b' := 0) (o' := 0) fun u hu => .next (imp u hu)
  simpa using r

/-- One row from its Request. -/
theorem req_row {l : Layer} {u : MachineState} (parts : CountedSupply z tree h mark i j l)
    (hu : ∃ (fs : History Place) (old d : MachineState) (p : Place),
      LogCap.ScanAt z tree h mark fs i j old ∧
      Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p ∧
      Request extra old d p (2^25-(i+1)) (26-(j+1)) l u ∧ Tables u) :
    FixedSegment image h (fun v => StageEnd z tree h mark i j l v ∨
        LogCap.Cut (LogCap.Ready z tree h mark) (i+1) (j+1) v) u
      (rowCost l).1 ((rowCost l).2 - 3082492 + handoffCost l) := by
  obtain ⟨fs, old, d, p, a, sel, req, tab⟩ := hu
  exact post_mono (row_with_decode a sel req tab parts) fun v hv =>
    hv.imp (fun e => ⟨fs, old, d, p, a, sel, e.1, e.2⟩) id

/-- Launch, decode and the ht2 row from a paid state. -/
theorem pay_row (x : ShrincsGolf.Input sub.sizes .sign) (init : z = initialState sub .sign x)
    {t : MachineState} (parts : CountedSupply z tree h mark i j .ht2)
    (start : LogCap.Pay z tree h mark i j t) :
    FixedSegment image h (fun v => StageEnd z tree h mark i j .ht2 v ∨
        LogCap.Cut (LogCap.Ready z tree h mark) (i+1) (j+1) v) t
      (rowCost .ht2).1 (424 + 5634 + ((rowCost .ht2).2 - 3082492 + handoffCost .ht2)) := by
  obtain ⟨fs, old, p, a, sel, pay⟩ := start
  obtain ⟨d, w, k, c, decode, walk, cost, req, tab⟩ := launch_with_decode x init a sel pay
  have run := req_row parts ⟨fs, old, d, p, a, sel, req, tab⟩
  exact (FixedSegment.steps (decode.trans walk) run).weaken le_rfl (by omega)

/-- The cycle allowance of the prefix segment (it plays no part in the block bound). -/
def prefixCycles : ℕ := 2^33

/-- The prefix segment: from a ready state to a stop of stratum `s` within
`1 + sharedPrefixBlocks s` blocks. -/
theorem prefix_segment (x : ShrincsGolf.Input sub.sizes .sign) (init : z = initialState sub .sign x)
    (parts : ∀ l, CountedSupply z tree h mark i j l) (s : Fin 3) {v : MachineState}
    (r : LogCap.Ready z tree h mark i j v) :
    FixedSegment image h (Stop z tree h mark i j s) v (1 + sharedPrefixBlocks s)
      (425 + prefixCycles) := by
  refine (LogCap.scan LogCap.installed.back r).bind ?_
  rintro t (cut | start)
  · exact (FixedSegment.next (Or.inr (Or.inl cut))).weaken (Nat.zero_le _) (Nat.zero_le _)
  have two := pay_row x init (parts .ht2) start
  rcases s with ⟨_ | _ | _ | n, hs⟩
  · -- stratum 0: ht2, ht1, ht0
    have run : FixedSegment image h (Stop z tree h mark i j ⟨0, hs⟩) t
        ((rowCost .ht2).1 + ((rowCost .ht1).1 + ((rowCost .ht0).1 + 0)))
        ((424 + 5634 + ((rowCost .ht2).2 - 3082492 + handoffCost .ht2)) +
          (((rowCost .ht1).2 - 3082492 + handoffCost .ht1) +
            (((rowCost .ht0).2 - 3082492 + handoffCost .ht0) + 0))) := by
      refine two.bind ?_
      rintro u (e2 | c2)
      · refine (req_row (parts .ht1) e2).bind ?_
        rintro w (e1 | c1)
        · refine (req_row (parts .ht0) e1).bind ?_
          rintro y (e0 | c0)
          · exact .next (Or.inl e0)
          · exact .next (Or.inr (Or.inr c0))
        · exact (FixedSegment.next (Or.inr (Or.inr c1))).weaken (Nat.zero_le _) (Nat.zero_le _)
      · exact (FixedSegment.next (Or.inr (Or.inr c2))).weaken (Nat.zero_le _) (Nat.zero_le _)
    refine run.weaken ?_ ?_
    · show _ ≤ hardBlocksHT 0 + hardBlocksHT 1 + hardBlocksHT 2
      decide
    · unfold prefixCycles; decide
  · -- stratum 1: ht2, ht1
    have run : FixedSegment image h (Stop z tree h mark i j ⟨1, hs⟩) t
        ((rowCost .ht2).1 + ((rowCost .ht1).1 + 0))
        ((424 + 5634 + ((rowCost .ht2).2 - 3082492 + handoffCost .ht2)) +
          (((rowCost .ht1).2 - 3082492 + handoffCost .ht1) + 0)) := by
      refine two.bind ?_
      rintro u (e2 | c2)
      · refine (req_row (parts .ht1) e2).bind ?_
        rintro w (e1 | c1)
        · exact .next (Or.inl e1)
        · exact .next (Or.inr (Or.inr c1))
      · exact (FixedSegment.next (Or.inr (Or.inr c2))).weaken (Nat.zero_le _) (Nat.zero_le _)
    refine run.weaken ?_ ?_
    · show _ ≤ hardBlocksHT 1 + hardBlocksHT 2
      decide
    · unfold prefixCycles; decide
  · -- stratum 2: ht2
    have run : FixedSegment image h (Stop z tree h mark i j ⟨2, hs⟩) t
        ((rowCost .ht2).1 + 0) ((424 + 5634 + ((rowCost .ht2).2 - 3082492 + handoffCost .ht2)) + 0) := by
      refine two.bind ?_
      rintro u (e2 | c2)
      · exact .next (Or.inl e2)
      · exact .next (Or.inr (Or.inr c2))
    refine run.weaken ?_ ?_
    · show _ ≤ hardBlocksHT 2
      decide
    · unfold prefixCycles; decide
  · exact absurd hs (by omega)

end Segment

/-! ### The pinned prefix end and costs -/

variable {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
  (mark : Sample D → Mark)

/-- Time `m` is a stop of stratum `s` for scan `i` at level `j`, or the run has exited. -/
def hitAt (s : Fin 3) (i j : ℕ) (x : Sample D) (m : ℕ) : Prop :=
  (runOpen sub sk x m ∧
      Stop (entryOf sub sk x) (tree x) (hashOf x) (mark x) i j s (runState sub sk x m)) ∨
    ¬ runOpen sub sk x m

/-- The prefix end: the first stop (or exit) at or after cut `i`. -/
def prefTime (s : Fin 3) (i : ℕ) (x : Sample D) : ℕ :=
  match liveAt sub sk tree mark i x with
  | none => cutTime sub sk (readyOf sub sk tree mark) i x
  | some j =>
    if e : ∃ m, cutTime sub sk (readyOf sub sk tree mark) i x ≤ m ∧
        hitAt sk tree mark s i j.val x m
    then Nat.find e else cutTime sub sk (readyOf sub sk tree mark) i x

def prefBlocks (s : Fin 3) (i : ℕ) (x : Sample D) : ℕ :=
  runBlocks sub sk x (prefTime sk tree mark s i x)

/-- Blocks of the scan and shared prefix beyond the scan block. -/
def prefCost (s : Fin 3) (i : ℕ) (x : Sample D) : ℕ :=
  prefBlocks sk tree mark s i x - feeAt sub sk tree mark i x - 1

/-- Blocks of the fresh tail: from the prefix end to cut `i+1` (or the end of the run). -/
def tailCost (s : Fin 3) (i : ℕ) (x : Sample D) : ℕ :=
  feeAt sub sk tree mark (i + 1) x - prefBlocks sk tree mark s i x

/-- At a live cut the fee is the blocks at the cut time. -/
theorem feeAt_live {i : ℕ} {x : Sample D} {j : Level}
    (hl : liveAt sub sk tree mark i x = some j) :
    feeAt sub sk tree mark i x =
      runBlocks sub sk x (cutTime sub sk (readyOf sub sk tree mark) i x) := by
  have e := Cuts.segment_fee (L := CYCLE_LIMIT) (readyOf sub sk tree mark) (runOpen sub sk)
    (runState sub sk) (runBlocks sub sk) (runBlocks_mono sub sk) x i
  have st := Cuts.segment_status (L := CYCLE_LIMIT) (readyOf sub sk tree mark) (runOpen sub sk)
    (runState sub sk) x i j hl
  have hl' : segmentLive
      (fun y => Cuts.status (readyOf sub sk tree mark y) (runOpen sub sk y) (runState sub sk y)
        CYCLE_LIMIT 0)
      (fun i y _ => Cuts.status (readyOf sub sk tree mark y) (runOpen sub sk y)
        (runState sub sk y) CYCLE_LIMIT (i + 1)) i x = some j := hl
  rw [hl', if_neg (Option.some_ne_none j)] at e
  unfold Cuts.cut at e
  rw [if_neg (by rw [st]; exact Option.some_ne_none j)] at e
  exact e

/-- **The shared prefix bound** at a live cut, for every stratum. -/
theorem shared_prefix
    (parts : ∀ (x : Sample D) i j l,
      CountedSupply (entryOf sub sk x) (tree x) (hashOf x) (mark x) i j l)
    {i : ℕ} {x : Sample D} {j : Level} (hl : liveAt sub sk tree mark i x = some j) (s : Fin 3) :
    feeAt sub sk tree mark (i + 1) x ≤
        feeAt sub sk tree mark i x + 1 + prefCost sk tree mark s i x + tailCost sk tree mark s i x ∧
      prefCost sk tree mark s i x ≤ sharedPrefixBlocks s := by
  refine ⟨by unfold prefCost tailCost; omega, ?_⟩
  obtain ⟨_, op, rd⟩ := trace_cut_ready sub sk (readyOf sub sk tree mark) i x j hl
  have seg := prefix_segment (sk, x.1) rfl (parts x i j.val) s rd
  obtain ⟨k, hb, hk⟩ := FixedSegment.reach_after (image := sub.image .sign) (h := hashOf x)
    (z := entryOf sub sk x) (n := cutTime sub sk (readyOf sub sk tree mark) i x) op seg
  have hit : hitAt sk tree mark s i j.val x (cutTime sub sk (readyOf sub sk tree mark) i x + k) :=
    hk
  have ex : ∃ m, cutTime sub sk (readyOf sub sk tree mark) i x ≤ m ∧
      hitAt sk tree mark s i j.val x m := ⟨_, Nat.le_add_right _ _, hit⟩
  have first : prefTime sk tree mark s i x ≤ cutTime sub sk (readyOf sub sk tree mark) i x + k := by
    unfold prefTime
    rw [hl]
    simp only [dif_pos ex]
    exact Nat.find_min' ex ⟨Nat.le_add_right _ _, hit⟩
  have mono := runBlocks_mono sub sk x first
  have fee := feeAt_live sk tree mark hl
  have hb' : runBlocks sub sk x (cutTime sub sk (readyOf sub sk tree mark) i x + k) ≤
      runBlocks sub sk x (cutTime sub sk (readyOf sub sk tree mark) i x) +
        (1 + sharedPrefixBlocks s) := hb
  unfold prefCost prefBlocks
  omega

/-! ### The selector kind -/

theorem stratum_lt {fs : History Place} {p : Place} {k : ℕ}
    (e : Uniform2752.PhysSelect.stratum fs p = some k) : k < 3 := by
  unfold Uniform2752.PhysSelect.stratum at e
  split_ifs at e <;> cases e <;> omega

theorem kind_shared_lt {m : Mark} {fs : History Place} {a : BitVec 256} {k : ℕ} {w}
    (e : Uniform2752.PhysSelect.kind m fs a = .shared k w) : k < 3 := by
  unfold Uniform2752.PhysSelect.kind at e
  cases hp : Uniform2752.Digest.pick m a with
  | none => rw [hp] at e; cases e
  | some p =>
    rw [hp] at e
    dsimp only at e
    unfold Uniform2752.PhysSelect.kindOf at e
    by_cases x : Uniform2752.PhysSelect.excluded fs p
    · rw [if_pos x] at e; cases e
    · rw [if_neg x] at e
      cases st : Uniform2752.PhysSelect.stratum fs p with
      | none => rw [st] at e; cases e
      | some k' => rw [st] at e; cases e; exact stratum_lt st

/-- A shared scan has selector kind `.shared (stratAt i) w` at its own data. -/
theorem shared_kind_at (s : Submission) {i : ℕ} {x : Sample D}
    (hk : kindAt s sk tree mark i x = .shared) :
    ∃ w, physKind s sk tree mark i x = .shared (stratAt s sk tree mark i x).val w := by
  unfold kindAt at hk
  cases e : physKind s sk tree mark i x with
  | skip => rw [e] at hk; cases hk
  | fresh w => rw [e] at hk; cases hk
  | shared k w =>
    have lt := kind_shared_lt e
    refine ⟨w, ?_⟩
    unfold stratAt
    rw [e]
    simp only [dif_pos lt]

/-- The reply at a coordinate of `D` is the sample's value there. -/
theorem hashOf_mem {x : Sample D} (q : D) : hashOf x q = x.2 q := by
  unfold hashOf
  simp [extend, q.2]

/-! ### `hshared_kind` of `replay_of_unread` on the concrete trace -/

/-- `hshared_kind` on `msgTrace` at message `m`, with `stratOf i j h = stratAt i (m, h)`,
`prefCost i j h = prefCost (stratAt i (m, h)) i (m, h)` and the same for `tailCost`. The class
data `markC fsC q₀ b₀` agree with the sample on each live class (`hmark`, `hfs`, `hq`, `hb`). -/
theorem hshared_kind_concrete {T : Type} (m : Message) (inner : ℕ → Level → Fin 3 → ℝ)
    (parts : ∀ (x : Sample D) i j l,
      CountedSupply (entryOf sub sk x) (tree x) (hashOf x) (mark x) i j l)
    (τ : ℕ → Level → (D → BitVec 256) → T) (q₀ : ℕ → Level → T → D) (b₀ : ℕ → Level → T → ℕ)
    (markC : ℕ → Level → T → Mark) (fsC : ℕ → Level → T → History Place)
    (hmark : ∀ i j c g, τ i j g = c → liveAt sub sk tree mark i (m, g) = some j →
      markC i j c = mark (m, g))
    (hfs : ∀ i j c g, τ i j g = c → liveAt sub sk tree mark i (m, g) = some j →
      fsC i j c = fsAt sub sk tree mark i (m, g))
    (hq : ∀ i j c g, τ i j g = c → liveAt sub sk tree mark i (m, g) = some j →
      (q₀ i j c : Query) = scanQuery sub sk i (m, g))
    (hb : ∀ i j c g, τ i j g = c → liveAt sub sk tree mark i (m, g) = some j →
      feeAt sub sk tree mark i (m, g) = b₀ i j c) :
    ∀ i, i < 2^25 → ∀ j c s g,
      τ i j g = c → (msgTrace sub sk tree mark m inner).live i g = some j →
      (msgTrace sub sk tree mark m inner).kind i g = .shared →
      stratAt sub sk tree mark i (m, g) = s →
      (∃ w, Uniform2752.PhysSelect.kind (markC i j c) (fsC i j c) (g (q₀ i j c)) = .shared s.val w) ∧
      (msgTrace sub sk tree mark m inner).fee (i + 1) g ≤
        b₀ i j c + 1 + prefCost sk tree mark (stratAt sub sk tree mark i (m, g)) i (m, g) +
          tailCost sk tree mark (stratAt sub sk tree mark i (m, g)) i (m, g) ∧
      prefCost sk tree mark (stratAt sub sk tree mark i (m, g)) i (m, g) ≤ sharedPrefixBlocks s := by
  intro i _ j c s g hc hl hk hs
  have hl' : liveAt sub sk tree mark i (m, g) = some j := hl
  have hk' : kindAt sub sk tree mark i (m, g) = .shared := hk
  obtain ⟨w, e⟩ := shared_kind_at sk tree mark sub hk'
  obtain ⟨hfee, hpre⟩ := shared_prefix sk tree mark parts hl' (stratAt sub sk tree mark i (m, g))
  refine ⟨⟨w, ?_⟩, ?_, ?_⟩
  · rw [hmark i j c g hc hl', hfs i j c g hc hl', ← hs]
    have hr : g (q₀ i j c) = scanReply sub sk i (m, g) := by
      unfold scanReply
      rw [← hq i j c g hc hl']
      exact (hashOf_mem (x := (m, g)) (q₀ i j c)).symm
    rw [hr]
    exact e
  · rw [← hb i j c g hc hl']
    exact hfee
  · rw [← hs]
    exact hpre

/-- `hshared_kind` with the keyed witness data (CERT.3.2.K): `mark := keyed mark0`, so the class
mark is `mark0 m` and `hmark` holds by `rfl`. -/
theorem hshared_kind_keyed {T : Type} (tree0 : Message → MachineState) (mark0 : Message → Mark)
    (m : Message) (inner : ℕ → Level → Fin 3 → ℝ)
    (parts : ∀ (x : Sample D) i j l,
      CountedSupply (entryOf sub sk x) (tree0 x.1) (hashOf x) (mark0 x.1) i j l)
    (τ : ℕ → Level → (D → BitVec 256) → T) (q₀ : ℕ → Level → T → D) (b₀ : ℕ → Level → T → ℕ)
    (fsC : ℕ → Level → T → History Place)
    (hfs : ∀ i j c g, τ i j g = c → liveAt sub sk (keyed tree0) (keyed mark0) i (m, g) = some j →
      fsC i j c = fsAt sub sk (keyed tree0) (keyed mark0) i (m, g))
    (hq : ∀ i j c g, τ i j g = c → liveAt sub sk (keyed tree0) (keyed mark0) i (m, g) = some j →
      (q₀ i j c : Query) = scanQuery sub sk i (m, g))
    (hb : ∀ i j c g, τ i j g = c → liveAt sub sk (keyed tree0) (keyed mark0) i (m, g) = some j →
      feeAt sub sk (keyed tree0) (keyed mark0) i (m, g) = b₀ i j c) :
    ∀ i, i < 2^25 → ∀ j c s g,
      τ i j g = c → (msgTrace sub sk (keyed tree0) (keyed mark0) m inner).live i g = some j →
      (msgTrace sub sk (keyed tree0) (keyed mark0) m inner).kind i g = .shared →
      stratAt sub sk (keyed tree0) (keyed mark0) i (m, g) = s →
      (∃ w, Uniform2752.PhysSelect.kind (mark0 m) (fsC i j c) (g (q₀ i j c)) = .shared s.val w) ∧
      (msgTrace sub sk (keyed tree0) (keyed mark0) m inner).fee (i + 1) g ≤
        b₀ i j c + 1 +
          prefCost sk (keyed tree0) (keyed mark0) (stratAt sub sk (keyed tree0) (keyed mark0) i (m, g))
            i (m, g) +
          tailCost sk (keyed tree0) (keyed mark0) (stratAt sub sk (keyed tree0) (keyed mark0) i (m, g))
            i (m, g) ∧
      prefCost sk (keyed tree0) (keyed mark0) (stratAt sub sk (keyed tree0) (keyed mark0) i (m, g))
          i (m, g) ≤ sharedPrefixBlocks s :=
  hshared_kind_concrete sk (keyed tree0) (keyed mark0) m inner parts τ q₀ b₀
    (fun _ _ _ => mark0 m) fsC (fun _ _ _ _ _ _ => rfl) hfs hq hb

#print axioms post_mono
#print axioms req_row
#print axioms pay_row
#print axioms prefix_segment
#print axioms feeAt_live
#print axioms shared_prefix
#print axioms stratum_lt
#print axioms kind_shared_lt
#print axioms shared_kind_at
#print axioms hashOf_mem
#print axioms hshared_kind_concrete
#print axioms hshared_kind_keyed

end
end Alias29.U2752.LogCap.Price
