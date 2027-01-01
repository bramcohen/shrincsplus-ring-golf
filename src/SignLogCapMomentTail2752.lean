import SignLogCapMomentObs2752
import SignLogCapMomentHashCongr2752
import SignLogCapMomentNextCut2752
import SignLogCapMomentChain2752
import EvaluatedExecuteSplit

/-! # The concrete fresh tail (CERT.3.2.7, `htail_fiber`)

See docs/reduction/SignLogCapMomentChain2752.md, section "The concrete chain".

* `runAt_stable`, `runOpen_down`: a stopped run stays stopped, with the same result.
* `feeAt_succ_cut`, `cutAt_of_live`: at a live cut `i`, the fee of `i+1` is `Cuts.cut (i+1)` and
  cut `i` is at `cutTime i`.
* `status_of_ready`: a cut at a `Ready` state is live.
* `ctxOf`, `repHash`: the stage context (keygen view, the seed reply, the scan reply, the entry
  event) and a hash that carries the two replies; `seed_agree`, `index_agree`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
noncomputable section
set_option autoImplicit false
open Classical

variable {D : Finset Query} (sk : SecretKey)

/-! ### Run facts -/

theorem runAt_stable {x : Sample D} {t : ℕ} (hx : (runAt sub sk x t).exit ≠ .unfinished) {n : ℕ}
    (hn : t ≤ n) : runAt sub sk x n = runAt sub sk x t := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold runAt
  rw [evaluated_execute_split]
  exact resume_of_ne _ _ hx

theorem runOpen_down {x : Sample D} {a b : ℕ} (hab : a ≤ b) (hb : runOpen sub sk x b) :
    runOpen sub sk x a := by
  by_contra ha
  have e := runAt_stable sk (x := x) ha hab
  exact ha (by unfold runOpen at hb ⊢; rw [← e]; exact hb)

theorem runBlocks_stable {x : Sample D} {t : ℕ} (hx : ¬ runOpen sub sk x t) {n : ℕ} (hn : t ≤ n) :
    runBlocks sub sk x n = runBlocks sub sk x t := by
  unfold runBlocks
  rw [runAt_stable sk hx hn]

variable (tree : Sample D → MachineState) (mark : Sample D → Mark)

theorem feeAt_succ_cut {i : ℕ} {x : Sample D} {j : Level}
    (hl : liveAt sub sk tree mark i x = some j) :
    feeAt sub sk tree mark (i + 1) x =
      Cuts.cut (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT
        (runBlocks sub sk x) (i + 1) := by
  have e := Cuts.segment_fee (L := CYCLE_LIMIT) (readyOf sub sk tree mark) (runOpen sub sk)
    (runState sub sk) (runBlocks sub sk) (runBlocks_mono sub sk) x (i + 1)
  have hl' : segmentLive
      (fun y => Cuts.status (readyOf sub sk tree mark y) (runOpen sub sk y) (runState sub sk y)
        CYCLE_LIMIT 0)
      (fun i y _ => Cuts.status (readyOf sub sk tree mark y) (runOpen sub sk y)
        (runState sub sk y) CYCLE_LIMIT (i + 1)) i x = some j := hl
  have hs : segmentLive
      (fun y => Cuts.status (readyOf sub sk tree mark y) (runOpen sub sk y) (runState sub sk y)
        CYCLE_LIMIT 0)
      (fun i y _ => Cuts.status (readyOf sub sk tree mark y) (runOpen sub sk y)
        (runState sub sk y) CYCLE_LIMIT (i + 1)) (i + 1) x =
      Cuts.status (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT
        (i + 1) := by
    unfold segmentLive
    rw [hl']
  rw [hs] at e
  by_cases h1 : Cuts.status (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x)
      CYCLE_LIMIT (i + 1) = none
  · rw [if_pos h1] at e
    unfold Cuts.cut
    rw [if_pos h1]
    exact e
  · rw [if_neg h1] at e
    exact e

theorem cutAt_of_live {i : ℕ} {x : Sample D} {j : Level}
    (hl : liveAt sub sk tree mark i x = some j) :
    Cuts.cutAt (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT i =
      some (cutTime sub sk (readyOf sub sk tree mark) i x, j.val) := by
  have st := Cuts.segment_status (L := CYCLE_LIMIT) (readyOf sub sk tree mark) (runOpen sub sk)
    (runState sub sk) x i j hl
  obtain ⟨n, e, ht, _⟩ := Cuts.status_some st
  rw [e]
  unfold cutTime
  rw [ht]

/-- A cut at a `Ready` state is live. -/
theorem status_of_ready {i n k : ℕ} {x : Sample D}
    (e : Cuts.cutAt (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT
      i = some (n, k)) :
    Cuts.status (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT i
      ≠ none := by
  have hr := (Cuts.cutAt_spec e).2.2
  have ha := LogCap.Ready.active hr
  unfold Cuts.status
  rw [e]
  simp only
  rw [dif_pos]
  · exact Option.some_ne_none _
  · exact ha

/-! ### The stage context -/

variable {α : Type} (top : OracleComp HashSpec α) (m : Message) (i : ℕ)
  (r0 : (D → BitVec 256) → Prop)

/-- The start state of the sign run at message `m`. -/
def zM : MachineState := initialState sub .sign (sk, m)

/-- The stage context: keygen view, seed reply, scan reply, entry event. -/
abbrev Ctx (D : Finset Query) := (D → Option (BitVec 256)) × BitVec 256 × BitVec 256 × Prop

def ctxOf (g : D → BitVec 256) : Ctx D :=
  (keyView top ((m, g) : Sample D), hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)),
    hashOf ((m, g) : Sample D) (SaltWire.index (zM sk m) (hashOf ((m, g) : Sample D)) i), r0 g)

/-- A hash carrying the seed reply and the scan reply of a context. -/
def repHash (c : Ctx D) : Hash := fun q =>
  if q = SaltWire.seed (zM sk m) then c.2.1
  else if q = SaltWire.stream (zM sk m) c.2.1 (BitVec.ofNat 64 i) then c.2.2.1 else 0

theorem repHash_seed (c : Ctx D) :
    @Eq (BitVec 256) (repHash sk m i c (SaltWire.seed (zM sk m))) c.2.1 := by
  unfold repHash
  rw [if_pos rfl]

theorem index_rep (c : Ctx D) :
    SaltWire.index (zM sk m) (repHash sk m i c) i =
      SaltWire.stream (zM sk m) c.2.1 (BitVec.ofNat 64 i) := by
  unfold SaltWire.index
  rw [repHash_seed]

theorem seed_agree (g : D → BitVec 256) :
    @Eq (BitVec 256) (hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)))
      (repHash sk m i (ctxOf sk top m i r0 g) (SaltWire.seed (zM sk m))) :=
  (repHash_seed sk m i (ctxOf sk top m i r0 g)).symm

/-- The scan reply agrees, over an abstract hash `h` whose seed and scan replies the context
holds. -/
theorem index_agree_of {h : Hash} (c : Ctx D)
    (hs : @Eq (BitVec 256) c.2.1 (h (SaltWire.seed (zM sk m))))
    (hi : @Eq (BitVec 256) c.2.2.1 (h (SaltWire.index (zM sk m) h i))) :
    @Eq (BitVec 256) (h (SaltWire.index (zM sk m) h i))
      (repHash sk m i c (SaltWire.index (zM sk m) (repHash sk m i c) i)) := by
  have hq' : SaltWire.index (zM sk m) h i = SaltWire.stream (zM sk m) c.2.1 (BitVec.ofNat 64 i) := by
    unfold SaltWire.index
    rw [hs]
  rw [index_rep]
  rw [hq'] at hi ⊢
  generalize hq : SaltWire.stream (zM sk m) c.2.1 (BitVec.ofNat 64 i) = q at hi ⊢
  unfold repHash
  by_cases h1 : q = SaltWire.seed (zM sk m)
  · rw [if_pos h1, hs, h1]
  · rw [if_neg h1, if_pos hq.symm]
    exact hi.symm

theorem index_agree (g : D → BitVec 256) :
    @Eq (BitVec 256)
      (hashOf ((m, g) : Sample D) (SaltWire.index (zM sk m) (hashOf ((m, g) : Sample D)) i))
      (repHash sk m i (ctxOf sk top m i r0 g)
        (SaltWire.index (zM sk m) (repHash sk m i (ctxOf sk top m i r0 g)) i)) :=
  index_agree_of sk m i (ctxOf sk top m i r0 g) rfl rfl

#print axioms runAt_stable
#print axioms runOpen_down
#print axioms runBlocks_stable
#print axioms feeAt_succ_cut
#print axioms cutAt_of_live
#print axioms status_of_ready
#print axioms seed_agree
#print axioms index_agree_of
#print axioms index_agree

end
end Alias29.U2752.LogCap.Price
