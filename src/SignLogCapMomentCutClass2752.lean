import SignLogCapMomentTail2752

/-! # The cut class (CERT.3.2, inputs of `replay_of_unread`)

See docs/reduction/SignLogCapMomentCutClass2752.md.

* `cutT`, `kap`: the cut time (or the fuel), and the class of cut `i`: cut time, the calls
  revealed up to it, the keygen view and the seed reply. Its type `K D` is finite.
* `cutAt_class`: one class has the same cuts `0..i`; so `liveAt_class`, `cutTime_class`,
  `cutState_class`, `feeAt_class` (live), `fsAt_class`, `scanQuery_class`.
* `kap_update`: updating the scan coordinate leaves the class unchanged, given `hunread` and
  `hkey` (and `scan_ne_seed`, proved).
* `cut_hinv`, `cut_hconst`, `cut_hlive`, `cut_hmark`, `cut_hfs`, `cut_hq`, `cut_hb`: the
  `replay_of_unread` / `hshared_kind_concrete` inputs for `τ i j := kap i`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

/-- `segmentLive` reads the statuses `0..i` only. -/
theorem segmentLive_congr {X : Type} (l0 : X → Option Level) (nl : ℕ → X → Level → Option Level)
    {x y : X} (h0 : l0 x = l0 y) :
    ∀ i, (∀ k, k < i → ∀ j, nl k x j = nl k y j) → segmentLive l0 nl i x = segmentLive l0 nl i y
  | 0, _ => h0
  | i + 1, h => by
    have ih := segmentLive_congr l0 nl h0 i fun k hk j => h k (Nat.lt_succ_of_lt hk) j
    unfold segmentLive
    rw [ih]
    cases segmentLive l0 nl i y with
    | none => rfl
    | some j => exact h i (Nat.lt_succ_self i) j

variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)

/-- The ready predicate of table `g`. -/
abbrev rdy (g : D → BitVec 256) : ℕ → ℕ → MachineState → Prop :=
  readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) ((m, g) : Sample D)

/-- The cuts of table `g`. -/
abbrev cutsG (g : D → BitVec 256) (k : ℕ) : Option (ℕ × ℕ) :=
  Cuts.cutAt (rdy sk top m tree0 mark0 g) (runOpen sub sk ((m, g) : Sample D))
    (runState sub sk ((m, g) : Sample D)) CYCLE_LIMIT k

/-- The time of cut `i`, or the fuel. -/
abbrev cutT (i : ℕ) (g : D → BitVec 256) : ℕ :=
  Cuts.timeL (rdy sk top m tree0 mark0 g) (runOpen sub sk ((m, g) : Sample D))
    (runState sub sk ((m, g) : Sample D)) CYCLE_LIMIT i

theorem cutT_le (i : ℕ) (g : D → BitVec 256) : cutT sk top m tree0 mark0 i g ≤ CYCLE_LIMIT := by
  unfold cutT Cuts.timeL
  cases h : Cuts.cutAt (rdy sk top m tree0 mark0 g) (runOpen sub sk ((m, g) : Sample D))
      (runState sub sk ((m, g) : Sample D)) CYCLE_LIMIT i with
  | none => exact le_rfl
  | some p =>
    obtain ⟨n, j⟩ := p
    exact (Cuts.cutAt_spec h).1.le

/-- The class data of cut `i`. -/
abbrev K (D : Finset Query) :=
  Fin (CYCLE_LIMIT + 1) × (D → Option (BitVec 256)) × (D → Option (BitVec 256)) × BitVec 256

example : Fintype (K D) := inferInstance

/-- The class of table `g` at cut `i`. -/
def kap (i : ℕ) (g : D → BitVec 256) : K D :=
  (⟨cutT sk top m tree0 mark0 i g, Nat.lt_succ_of_le (cutT_le sk top m tree0 mark0 i g)⟩,
    obsAt sub sk m (cutT sk top m tree0 mark0 i g) g, keyView top ((m, g) : Sample D),
    hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)))

/-- Equal keygen views and seed replies give the same ready predicate. -/
theorem rdy_iff {g g' : D → BitVec 256}
    (ek : keyView top ((m, g) : Sample D) = keyView top ((m, g') : Sample D))
    (es : @Eq (BitVec 256) (hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)))
      (hashOf ((m, g') : Sample D) (SaltWire.seed (zM sk m)))) (a b : ℕ) (v : MachineState) :
    rdy sk top m tree0 mark0 g a b v ↔ rdy sk top m tree0 mark0 g' a b v := by
  unfold rdy readyOf keyedView
  rw [ek]
  exact ready_congr es

/-- Equal reveals at `T`, keygen views and seed replies give the same cuts `0..i` when
`cutT i g ≤ T`. -/
theorem cutsG_agree {i T : ℕ} {g g' : D → BitVec 256} (hT : cutT sk top m tree0 mark0 i g ≤ T)
    (eo : obsAt sub sk m T g = obsAt sub sk m T g')
    (ek : keyView top ((m, g) : Sample D) = keyView top ((m, g') : Sample D))
    (es : @Eq (BitVec 256) (hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)))
      (hashOf ((m, g') : Sample D) (SaltWire.seed (zM sk m)))) :
    ∀ k, k ≤ i → cutsG sk top m tree0 mark0 g k = cutsG sk top m tree0 mark0 g' k := by
  apply Cuts.cutAt_eq_upto hT
  · intro n hn
    unfold runOpen
    rw [runAt_det sub sk m eo hn]
  · intro n hn a b
    unfold runState
    rw [runAt_det sub sk m eo hn]
    exact rdy_iff sk top m tree0 mark0 ek es a b _

variable {sk top m tree0 mark0}

section Class
variable {i : ℕ} {g g' : D → BitVec 256} (e : kap sk top m tree0 mark0 i g = kap sk top m tree0 mark0 i g')
include e

theorem kap_T : cutT sk top m tree0 mark0 i g = cutT sk top m tree0 mark0 i g' :=
  congrArg (fun c : K D => c.1.val) e

theorem kap_obs : obsAt sub sk m (cutT sk top m tree0 mark0 i g) g =
    obsAt sub sk m (cutT sk top m tree0 mark0 i g) g' := by
  have e2 : obsAt sub sk m (cutT sk top m tree0 mark0 i g) g =
      obsAt sub sk m (cutT sk top m tree0 mark0 i g') g' := congrArg (fun c : K D => c.2.1) e
  rw [e2, kap_T e]

theorem kap_key : keyView top ((m, g) : Sample D) = keyView top ((m, g') : Sample D) :=
  congrArg (fun c : K D => c.2.2.1) e

theorem kap_seed : @Eq (BitVec 256) (hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)))
    (hashOf ((m, g') : Sample D) (SaltWire.seed (zM sk m))) :=
  congrArg (fun c : K D => c.2.2.2) e

theorem cutAt_class : ∀ k, k ≤ i → cutsG sk top m tree0 mark0 g k = cutsG sk top m tree0 mark0 g' k :=
  cutsG_agree sk top m tree0 mark0 le_rfl (kap_obs e) (kap_key e) (kap_seed e)

theorem runAt_class {n : ℕ} (hn : n ≤ cutT sk top m tree0 mark0 i g) :
    runAt sub sk ((m, g) : Sample D) n = runAt sub sk ((m, g') : Sample D) n :=
  runAt_det sub sk m (kap_obs e) hn

theorem liveAt_class : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) =
    liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g') : Sample D) := by
  have hst : ∀ k, k ≤ i →
      Cuts.status (rdy sk top m tree0 mark0 g) (runOpen sub sk ((m, g) : Sample D))
        (runState sub sk ((m, g) : Sample D)) CYCLE_LIMIT k =
      Cuts.status (rdy sk top m tree0 mark0 g') (runOpen sub sk ((m, g') : Sample D))
        (runState sub sk ((m, g') : Sample D)) CYCLE_LIMIT k := by
    intro k hk
    unfold Cuts.status
    have c := cutAt_class e k hk
    unfold cutsG at c
    rw [c]
  unfold liveAt
  exact segmentLive_congr (live0 sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)))
    (nextLive sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)))
    (hst 0 (Nat.zero_le _)) i fun k hk _ => hst (k + 1) hk

theorem cutTime_class :
    cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D) =
      cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i
        ((m, g') : Sample D) := by
  have c := cutAt_class e i le_rfl
  unfold cutsG at c
  unfold cutTime Cuts.time
  exact congrArg (fun o => (o.map Prod.fst).getD 0) c

omit e in
theorem cutTime_le_cutT :
    cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i ((m, g) : Sample D) ≤
      cutT sk top m tree0 mark0 i g := by
  unfold cutTime Cuts.time cutT Cuts.timeL
  cases Cuts.cutAt (rdy sk top m tree0 mark0 g) (runOpen sub sk ((m, g) : Sample D))
      (runState sub sk ((m, g) : Sample D)) CYCLE_LIMIT i with
  | none => exact Nat.zero_le _
  | some p => exact le_rfl

theorem cutState_class :
    cutState sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) =
      cutState sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g') : Sample D) := by
  unfold cutState
  rw [← cutTime_class e]
  have r := runAt_class e cutTime_le_cutT
  unfold runState
  rw [r]

theorem scanQuery_class :
    scanQuery sub sk i ((m, g) : Sample D) = scanQuery sub sk i ((m, g') : Sample D) := by
  unfold scanQuery
  exact index_congr (kap_seed e) i

theorem seedHash_class :
    seedHash sub sk ((m, g) : Sample D) = seedHash sub sk ((m, g') : Sample D) := by
  funext q
  exact kap_seed e

theorem fsAt_class :
    fsAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) =
      fsAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g') : Sample D) := by
  unfold fsAt
  rw [liveAt_class e]
  cases liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g') : Sample D) with
  | none => rfl
  | some j =>
    simp only
    have ek := kap_key e
    have et : keyedView tree0 top ((m, g) : Sample D) = keyedView tree0 top ((m, g') : Sample D) := by
      unfold keyedView
      rw [ek]
    have em : keyedView mark0 top ((m, g) : Sample D) = keyedView mark0 top ((m, g') : Sample D) := by
      unfold keyedView
      rw [ek]
    have ent : entryOf sub sk ((m, g) : Sample D) = entryOf sub sk ((m, g') : Sample D) := rfl
    rw [et, em, ent, seedHash_class e, cutState_class e]

end Class

variable (sk top m tree0 mark0)

theorem feeAt_cutTime {i : ℕ} {x : Sample D} {j : Level}
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i x = some j) :
    feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) i x =
      runBlocks sub sk x (cutTime sub sk (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top)) i x) := by
  have e := Cuts.segment_fee (L := CYCLE_LIMIT) (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top))
    (runOpen sub sk) (runState sub sk) (runBlocks sub sk) (runBlocks_mono sub sk) x i
  have hl' : segmentLive
      (fun y => Cuts.status (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) y)
        (runOpen sub sk y) (runState sub sk y) CYCLE_LIMIT 0)
      (fun i y _ => Cuts.status (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) y)
        (runOpen sub sk y) (runState sub sk y) CYCLE_LIMIT (i + 1)) i x = some j := hl
  rw [hl', if_neg (Option.some_ne_none _)] at e
  have st := Cuts.segment_status (L := CYCLE_LIMIT) (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top))
    (runOpen sub sk) (runState sub sk) x i j hl
  have e' : feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) i x =
      Cuts.cut (readyOf sub sk (keyedView tree0 top) (keyedView mark0 top) x) (runOpen sub sk x)
        (runState sub sk x) CYCLE_LIMIT (runBlocks sub sk x) i := e
  rw [e']
  unfold Cuts.cut
  rw [st, if_neg (Option.some_ne_none _)]
  rfl

variable {sk top m tree0 mark0}

theorem feeAt_class {i : ℕ} {g g' : D → BitVec 256} (e : kap sk top m tree0 mark0 i g = kap sk top m tree0 mark0 i g')
    {j : Level}
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j) :
    feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) =
      feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g') : Sample D) := by
  have hl' := hl
  rw [liveAt_class e] at hl'
  rw [feeAt_cutTime sk top tree0 mark0 hl, feeAt_cutTime sk top tree0 mark0 hl', ← cutTime_class e]
  unfold runBlocks
  rw [runAt_class e cutTime_le_cutT]

/-! ### The scan coordinate -/

/-- The scan query is not the seed. -/
theorem scan_ne_seed (i : ℕ) (x : Sample D) :
    scanQuery sub sk i x ≠ SaltWire.seed (entryOf sub sk x) := by
  unfold scanQuery SaltWire.index
  rw [SaltWire.stream_eq]
  exact SaltWire.seed_ne _ _

variable (sk top m tree0 mark0)

/-- **Invariance.** Updating the scan coordinate of cut `i` keeps the class, when the sign run
does not call it within `cutT i` steps (`hunread`) and the keygen computation does not call it
(`hkey`). -/
theorem kap_update {i : ℕ} {g : D → BitVec 256} (q : D)
    (hq : (q : Query) = scanQuery sub sk i ((m, g) : Sample D))
    (hunread : (q : Query) ∉ Uniform2752.Asked.calls (hashOf ((m, g) : Sample D))
      (Riscv.execute (sub.image .sign) (cutT sk top m tree0 mark0 i g) (entryOf sub sk ((m, g) : Sample D))))
    (hkey : (q : Query) ∉ keyRead top ((m, g) : Sample D)) (a : BitVec 256) :
    kap sk top m tree0 mark0 i (Function.update g q a) = kap sk top m tree0 mark0 i g := by
  set g' := Function.update g q a with hg'
  have off : ∀ r : Query, r ≠ (q : Query) →
      hashOf ((m, g') : Sample D) r = hashOf ((m, g) : Sample D) r := by
    intro r hr
    by_cases hD : r ∈ D
    · rw [hashOf_mem (x := ((m, g') : Sample D)) ⟨r, hD⟩, hashOf_mem (x := ((m, g) : Sample D)) ⟨r, hD⟩]
      show Function.update g q a ⟨r, hD⟩ = g ⟨r, hD⟩
      exact Function.update_of_ne (fun h => hr (congrArg Subtype.val h)) _ _
    · rw [hashOf_out hD, hashOf_out hD]
  have offD : ∀ d : D, (d : Query) ≠ (q : Query) → g' d = g d := fun d hd =>
    Function.update_of_ne (fun h => hd (congrArg Subtype.val h)) _ _
  set T := cutT sk top m tree0 mark0 i g with hT
  have ent : entryOf sub sk ((m, g') : Sample D) = entryOf sub sk ((m, g) : Sample D) := rfl
  -- the sign run makes the same calls up to `T`
  have ec := calls_on_calls (hashOf ((m, g) : Sample D)) (hashOf ((m, g') : Sample D))
    (Riscv.execute (sub.image .sign) T (entryOf sub sk ((m, g) : Sample D)))
    fun r hr => off r fun h => hunread (h ▸ hr)
  have eo : obsAt sub sk m T g = obsAt sub sk m T g' := by
    funext d
    unfold obsAt
    rw [ent, ec]
    by_cases hd : (d : Query) ∈ Uniform2752.Asked.calls (hashOf ((m, g) : Sample D))
        (Riscv.execute (sub.image .sign) T (entryOf sub sk ((m, g) : Sample D)))
    · rw [if_pos hd, if_pos hd, offD d fun h => hunread (h ▸ hd)]
    · rw [if_neg hd, if_neg hd]
  -- the keygen view
  have ekc := calls_on_calls (hashOf ((m, g) : Sample D)) (hashOf ((m, g') : Sample D)) top
    fun r hr => off r fun h => hkey (h ▸ hr)
  have ek : keyView top ((m, g) : Sample D) = keyView top ((m, g') : Sample D) := by
    funext d
    unfold keyView keyRead
    rw [ekc]
    by_cases hd : (d : Query) ∈ Uniform2752.Asked.calls (hashOf ((m, g) : Sample D)) top
    · rw [if_pos hd, if_pos hd]
      exact congrArg some (offD d fun h => hkey (h ▸ hd)).symm
    · rw [if_neg hd, if_neg hd]
  -- the seed reply
  have hsq : SaltWire.seed (zM sk m) ≠ (q : Query) := by
    rw [hq]
    exact (scan_ne_seed i ((m, g) : Sample D)).symm
  have es : @Eq (BitVec 256) (hashOf ((m, g) : Sample D) (SaltWire.seed (zM sk m)))
      (hashOf ((m, g') : Sample D) (SaltWire.seed (zM sk m))) := (off _ hsq).symm
  -- the cuts and the cut time
  have cs := cutsG_agree sk top m tree0 mark0 (le_of_eq hT.symm) eo ek es
  have eT : cutT sk top m tree0 mark0 i g' = T := by
    have c := cs i le_rfl
    unfold cutsG at c
    rw [hT]
    unfold cutT Cuts.timeL
    rw [c]
  unfold kap
  refine Prod.ext (Fin.ext eT) (Prod.ext ?_ (Prod.ext ek.symm es.symm))
  show obsAt sub sk m (cutT sk top m tree0 mark0 i g') g' = obsAt sub sk m T g
  rw [eT]
  exact eo.symm

/-! ### The inputs of `replay_of_unread` for `τ i j := kap i` -/

variable (hD : ∀ (i : ℕ) (g : D → BitVec 256), scanQuery sub sk i ((m, g) : Sample D) ∈ D)

/-- The scan coordinate as an element of `D`. -/
def sq (i : ℕ) (g : D → BitVec 256) : D := ⟨scanQuery sub sk i ((m, g) : Sample D), hD i g⟩

/-- The class functions. -/
def q0C (i : ℕ) (c : K D) : D :=
  onClass (kap sk top m tree0 mark0 i) (sq sk m hD i) (sq sk m hD i fun _ => 0) c

def b0C (i : ℕ) (c : K D) : ℕ :=
  onClass (kap sk top m tree0 mark0 i)
    (fun g => feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D)) 0 c

def fsC (i : ℕ) (c : K D) : History Place :=
  onClass (kap sk top m tree0 mark0 i)
    (fun g => fsAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D)) [] c

def markC (i : ℕ) (c : K D) : Mark :=
  onClass (kap sk top m tree0 mark0 i) (fun g => keyedView mark0 top ((m, g) : Sample D))
    (keyedView mark0 top ((m, fun _ => 0) : Sample D)) c

variable {hD} {sk top m tree0 mark0}

theorem q0C_eq (i : ℕ) (g : D → BitVec 256) :
    q0C sk top m tree0 mark0 hD i (kap sk top m tree0 mark0 i g) = sq sk m hD i g :=
  onClass_eq _ _ _ fun _ e => Subtype.ext (scanQuery_class e)

theorem cut_hq (i : ℕ) (j : Level) (c : K D) (g : D → BitVec 256) (hc : kap sk top m tree0 mark0 i g = c)
    (_ : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j) :
    (q0C sk top m tree0 mark0 hD i c : Query) = scanQuery sub sk i ((m, g) : Sample D) := by
  rw [← hc, q0C_eq]
  rfl

theorem cut_hmark (i : ℕ) (j : Level) (c : K D) (g : D → BitVec 256) (hc : kap sk top m tree0 mark0 i g = c)
    (_ : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j) :
    markC sk top m tree0 mark0 i c = keyedView mark0 top ((m, g) : Sample D) := by
  rw [← hc]
  exact onClass_eq _ _ _ fun _ e => by unfold keyedView; rw [kap_key e]

theorem cut_hfs (i : ℕ) (j : Level) (c : K D) (g : D → BitVec 256) (hc : kap sk top m tree0 mark0 i g = c)
    (_ : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j) :
    fsC sk top m tree0 mark0 i c = fsAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) := by
  rw [← hc]
  exact onClass_eq _ _ _ fun _ e => fsAt_class e

theorem cut_hb (i : ℕ) (j : Level) (c : K D) (g : D → BitVec 256) (hc : kap sk top m tree0 mark0 i g = c)
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j) :
    feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) =
      b0C sk top m tree0 mark0 i c := by
  rw [← hc]
  exact (onClass_eq (kap sk top m tree0 mark0 i)
    (fun g => feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D)) 0
    (y := g) fun _ e => (feeAt_class e.symm hl).symm).symm

/-- **`hconst`.** -/
theorem cut_hconst (i : ℕ) (j : Level) (c : K D)
    (hex : ∃ g, kap sk top m tree0 mark0 i g = c ∧
      liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j) :
    ∀ g, kap sk top m tree0 mark0 i g = c →
      liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j := by
  obtain ⟨g0, hc0, hl0⟩ := hex
  intro g hc
  rw [liveAt_class (hc.trans hc0.symm)]
  exact hl0

/-- **`hlive`.** -/
theorem cut_hlive (i : ℕ) (j : Level) (c : K D) (g : D → BitVec 256) (hc : kap sk top m tree0 mark0 i g = c)
    (hl : liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j) :
    (fsC sk top m tree0 mark0 i c).length = j.val ∧
      feeAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) =
        b0C sk top m tree0 mark0 i c := by
  refine ⟨?_, cut_hb i j c g hc hl⟩
  rw [cut_hfs i j c g hc hl]
  exact (fsAt_scanAt sub sk (keyedView tree0 top) (keyedView mark0 top) hl).length

/-- **`hinv`** on a class with a live witness, given `hunread` at live tables and `hkey`.
(`hunread` at every table is false: g6r7, SignLogScanUnread2752.md.) -/
theorem cut_hinv (i : ℕ) (j : Level)
    (hunread : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g) : Sample D) = some j →
      scanQuery sub sk i ((m, g) : Sample D) ∉
        Uniform2752.Asked.calls (hashOf ((m, g) : Sample D))
          (Riscv.execute (sub.image .sign) (cutT sk top m tree0 mark0 i g) (entryOf sub sk ((m, g) : Sample D))))
    (hkey : ∀ g : D → BitVec 256, scanQuery sub sk i ((m, g) : Sample D) ∉ keyRead top ((m, g) : Sample D))
    (c : K D) (hex : ∃ g0, kap sk top m tree0 mark0 i g0 = c ∧
      liveAt sub sk (keyedView tree0 top) (keyedView mark0 top) i ((m, g0) : Sample D) = some j)
    (g : D → BitVec 256) (a : BitVec 256) :
    kap sk top m tree0 mark0 i g = c ↔
      kap sk top m tree0 mark0 i (Function.update g (q0C sk top m tree0 mark0 hD i c) a) = c := by
  have live := cut_hconst (sk := sk) (top := top) (m := m) (tree0 := tree0) (mark0 := mark0) i j c hex
  constructor
  · intro hc
    have hl := live g hc
    subst hc
    rw [q0C_eq]
    exact kap_update sk top m tree0 mark0 (sq sk m hD i g) rfl (hunread g hl) (hkey g) a
  · intro hc
    set q := q0C sk top m tree0 mark0 hD i c with hqdef
    set g' := Function.update g q a with hg'
    have hl' := live g' hc
    have hq' : q = sq sk m hD i g' := by
      rw [hqdef, ← hc, q0C_eq]
    have back := kap_update sk top m tree0 mark0 (sq sk m hD i g') rfl (hunread g' hl') (hkey g') (g q)
    rw [← hq', hg', Function.update_idem, Function.update_eq_self] at back
    rw [back, hc]

#print axioms segmentLive_congr
#print axioms cutT_le
#print axioms rdy_iff
#print axioms cutsG_agree
#print axioms cutAt_class
#print axioms liveAt_class
#print axioms cutState_class
#print axioms fsAt_class
#print axioms feeAt_cutTime
#print axioms feeAt_class
#print axioms scan_ne_seed
#print axioms kap_update
#print axioms cut_hq
#print axioms cut_hmark
#print axioms cut_hfs
#print axioms cut_hb
#print axioms cut_hconst
#print axioms cut_hlive
#print axioms cut_hinv

end
end Alias29.U2752.LogCap.Price
