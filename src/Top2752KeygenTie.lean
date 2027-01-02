import TopReturn2752
import Top2752ScanUsual
import Images2752
import HonestDirectMoments

/-!
# The keygen machine tie, reduced to four named image facts

Status: proves `model` (by definition) and reduces `path`, and with it the keygen moment bound, to
the four machine facts of `Tie`; not shown: any field of `Tie` (no SimRun of the HT3 image is
proved here).

Statement.
* The machine pair is `TopCall.pair`, two words per node (`BitVec 128`), while the scan's nodes are
  `BitVec 129`. `narrow` keeps the low 128 bits of each node.
* `plan := ⟨fun sk => Option.map narrow <$> Top.root scanFull sk, (0,0), Pk.root⟩`, and
  `model : plan.tree sk = Option.map narrow <$> Top.root scanFull sk` holds by `rfl`.
* `Local.allowance_budget_map` and `keygen_budget_map`: `allowance_budget` and `keygen_budget` of
  `Top2752ScanUsual`, for a tree that is the scan root under any map of the pair (the map
  changes no block count, `compBlocks_map`).
* `Tie sk`: the image facts `path` needs. Each one is a SimRun of the 2,752 keygen image against one
  piece of `Top.root scanFull sk`, or a hash-free `Steps`. Two state predicates are inputs:
  `Seek ls z`, the state after the leaf phase with marks `ls`, and `Pass T o w`, the state after the
  first pass with outcome `o`.
  - `leaves`: from the state after the 12-step entry (`TopCall.keygen_leaves`), a SimRun of
    `Top.leaves sk` ending in `Seek`;
  - `first`: from `Seek ls`, a SimRun of `firstPass (triples ls)` ending in `Pass`;
  - `picked`: from `Pass T (.picked a b)`, hash-free steps to `Terminal 0x1148` with the pair
    `narrow (a.val, b.val)`, with the link saved;
  - `retry`: from `Pass T (.retry x)`, a SimRun of `recover T x` ending in `Terminal 0x1148`
    with its narrowed pair, with the link saved.
  Each has a step allowance, a block cap and a cycle allowance `130 * blocks + X`. SimRun covers
  every branch of the ideal computation, including branches that no hash function realises.
* `path_of_tie`: `Keygen.Local` for the original signer with budget `⟨12, BL+BP+BR, XL+XP+XR+XK, 104⟩`, given that
  the step allowances fit (`hm`). This is `TopCall.keygen_local`, and the root tail is already
  proved there.
* `keygen_moment_of_tie`: with `fits`, the keygen moment bound
  `images2752.budgetMoment sk .keygen BUDGET_KEYGEN ≤ 2^COMPRESSION_TAIL_PARAMETER`.
-/

namespace Alias29.U2752.Keygen
open ShrincsGolf Alias29.Contest OracleComp
open Uniform2752.Top Uniform2752.Top.Allowance
open Alias29.U2752.Top.Tape (Dscan usual)
open ShrincsGolfCandidate.S2795.Machine.Base (compBlocks_map)

/-- `Local.allowance_budget` when the tree is the scan root under a map of the pair. -/
theorem Local.allowance_budget_map {Pad Ω P A : Type} [Fintype Pad] [Nonempty Pad] [Fintype Ω]
    [Fintype P] [Nonempty P] {s : Submission} {b : Budget} {d : Plan A}
    {sk : SecretKey} (path : Local s b d sk) (fits : b.bound < CYCLE_LIMIT)
    (scan : Top.Scan) (f : Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node → A)
    (model : d.tree sk = Option.map f <$> Top.root scan sk)
    (D : Finset Query) (covers : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (split : (D → BitVec 256) × Pad ≃ Ω) (x : ∀ i : Site, Draw Ω i)
    (sample : Ω ≃ P × experiment.Ω) (good : Ω → Prop)
    (usual : ∀ ω, good ω →
      Top.scanBlocks scan sk (extend D ∅ (split.symm ω).1) ≤ 18 + reads (sample ω).2)
    (rare : ∀ ω, ¬ good ω → Exceptional x ω)
    (cap : ∀ ω, ¬ good ω →
      Top.scanBlocks scan sk (extend D ∅ (split.symm ω).1) ≤ 412 + 18 + twoPass) :
    s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER := by
  refine path.search_budget fits D covers split x _ good ?_ rare ?_ (masked sample good) permit
  · intro ω h
    rw [model, compBlocks_map, Top.root_blocks, show Search.prefixCost = 381135 by decide +kernel]
    have := usual ω h
    omega
  · intro ω h
    rw [model, compBlocks_map, Top.root_blocks, show Search.prefixCost = 381135 by decide +kernel]
    have := cap ω h
    omega

/-- `keygen_budget` when the tree is the scan root under a map of the pair. -/
theorem keygen_budget_map {A : Type} {s : Submission} {b : Budget} {d : Plan A} {sk : SecretKey}
    (path : Local s b d sk) (fits : b.bound < CYCLE_LIMIT)
    (f : Alias29.Images.FieldTree.Node × Alias29.Images.FieldTree.Node → A)
    (model : d.tree sk = Option.map f <$> Top.root Top.scanFull sk) :
    s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER := by
  classical
  let D : Finset Query := footprint (liftM (d.tree sk) : OracleComp World _) ∪ Dscan
  exact Local.allowance_budget_map path fits Top.scanFull f model D Finset.subset_union_left
    (swapSplit D (Top.root Top.scanFull sk)) (draws (Rest D))
    (sampleEquiv (Rest D)) (good (Rest D))
    (fun ω hg => usual sk Finset.subset_union_right ω hg)
    (fun ω hg => rare_of_not_good (Rest D) ω hg)
    (fun ω _ => Top.scanFull_blocks _ sk)

end Alias29.U2752.Keygen

namespace Alias29.U2752.KeygenTie
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Top (Leaf triples firstPass recover fullPass scanFull Outcome Half Tree)
open Alias29.Images.FieldTree (Node)
set_option autoImplicit false

/-- The machine's pair: the low 128 bits of each scan node, as `TopCall.pair` reads two words. -/
def narrow (p : Node × Node) : Keygen.RootPackets.Pair := (p.1.setWidth 128, p.2.setWidth 128)

/-- The keygen plan whose tree is the root of both scan passes, narrowed to the machine pair. -/
def plan : Keygen.Plan Keygen.RootPackets.Pair :=
  ⟨fun sk => Option.map narrow <$> Top.root scanFull sk, (0, 0), Alias29.Images.Pk.root⟩

theorem model (sk : SecretKey) : plan.tree sk = Option.map narrow <$> Top.root scanFull sk := rfl

/-- The image facts for `path`, each against one piece of `Top.root scanFull sk`. -/
structure Tie (sk : SecretKey) where
  /-- The machine after the leaf phase, holding the marks `ls`. -/
  Seek : List Leaf → MachineState → Prop
  /-- The machine after the first pass on `T`, with outcome `o`. -/
  Pass : List (Node × Node × Node) → Outcome → MachineState → Prop
  mL : Nat
  BL : Nat
  XL : Nat
  mP : Nat
  BP : Nat
  XP : Nat
  mK : Nat
  XK : Nat
  mR : Nat
  BR : Nat
  XR : Nat
  leaves : ∀ u t,
    Keygen.Invocation Keygen.Image2752.image 300 sk (initialState (submission Keygen.Image2752.image Signer.image Verifier.image) .keygen sk) u →
    TopCall.Leaves 0x1148 u t →
    SimRun Keygen.Image2752.image t (Top.leaves sk) mL (fun z ls c =>
      c.blocks ≤ BL ∧ c.cycles ≤ 130 * c.blocks + XL ∧ Seek ls z)
  first : ∀ ls z, Seek ls z →
    SimRun Keygen.Image2752.image z (firstPass (triples ls)) mP (fun w o c =>
      c.blocks ≤ BP ∧ c.cycles ≤ 130 * c.blocks + XP ∧ Pass (triples ls) o w)
  picked : ∀ T a b w, Pass T (.picked a b) w →
    ∃ k cyc z, k ≤ mK ∧ cyc ≤ XK ∧ Steps Keygen.Image2752.image w k cyc z ∧
      TopCall.Terminal 0x1148 z (some (narrow (a.val, b.val))) ∧ TopCall.Saved z 0x1020
  retry : ∀ T x w, Pass T (.retry x) w →
    SimRun Keygen.Image2752.image w (recover T x) mR (fun z o c =>
      c.blocks ≤ BR ∧ c.cycles ≤ 130 * c.blocks + XR ∧
      TopCall.Terminal 0x1148 z (o.map (narrow ∘ scanFull.pair)) ∧ TopCall.Saved z 0x1020)

variable {sk : SecretKey}

/-- The keygen budget the tie gives: the 12-step entry, the three phases, the 104-cycle root. -/
def budgetOf (T : Tie sk) : Keygen.Budget :=
  ⟨12, T.BL + T.BP + T.BR, T.XL + T.XP + T.XR + T.XK, 104⟩

/-- Both passes from `Seek`, with the pair of the result. -/
theorem scan_part (T : Tie sk) {ls : List Leaf} {z : MachineState} (hz : T.Seek ls z) :
    SimRun Keygen.Image2752.image z
      (Option.map narrow <$> (Option.map scanFull.pair <$> scanFull.run (triples ls)))
      (T.mP + (T.mK + T.mR)) (fun w x c =>
        c.blocks ≤ T.BP + T.BR ∧ c.cycles ≤ 130 * c.blocks + (T.XP + T.XR + T.XK) ∧
        TopCall.Terminal 0x1148 w x ∧ TopCall.Saved w 0x1020) := by
  show SimRun _ z (Option.map narrow <$> (Option.map scanFull.pair <$> fullPass (triples ls))) _ _
  unfold fullPass
  refine (SimRun.map (Option.map narrow) (SimRun.map (Option.map scanFull.pair) (SimRun.bind (T.first ls z hz) (m₂ := T.mK + T.mR)
    (P₂ := fun _ _ _ w o c => c.blocks ≤ T.BR ∧ c.cycles ≤ 130 * c.blocks + (T.XR + T.XK) ∧
      TopCall.Terminal 0x1148 w (o.map (narrow ∘ scanFull.pair)) ∧ TopCall.Saved w 0x1020)
    (fun w o c₁ hp _ => ?_)))).conseq le_rfl ?_
  · cases o with
    | picked a b =>
      obtain ⟨k, cyc, z', hk, hc, st, tm, sv⟩ := T.picked _ a b w hp.2.2
      refine (SimRun.of_steps_val (some (a, b)) st).conseq (by omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨Nat.zero_le _, by simp only; omega, tm, sv⟩
    | retry x =>
      refine (T.retry _ x w hp.2.2).conseq (by omega) ?_
      rintro _ _ _ ⟨b, y, tm, sv⟩ _
      exact ⟨b, by omega, tm, sv⟩
  · rintro w x c ⟨_, ⟨o, ⟨t, a, c₁, c₂, ⟨b1, y1, _⟩, _, ⟨b2, y2, tm, sv⟩, _, rfl⟩, rfl⟩, rfl⟩ _
    simp only [ExecCost.add]
    refine ⟨by omega, by omega, ?_, sv⟩
    cases o <;> exact tm

/-- `path` from the tie: `TopCall.keygen_local` with the tree `Top.root scanFull`, the leaf
phase, then both passes. The keygen path permits either sign image. -/
theorem path_of_tie_for_signer (sg : Image) (T : Tie sk)
    (hm : T.mL + (T.mP + (T.mK + T.mR)) ≤
      130 * (T.BL + T.BP + T.BR) + (T.XL + T.XP + T.XR + T.XK)) :
    Keygen.Local (submission Keygen.Image2752.image sg Verifier.image)
      ⟨12, T.BL + T.BP + T.BR, T.XL + T.XP + T.XR + T.XK, 104⟩
      ⟨plan.tree, (0, 0), Alias29.Images.Pk.root⟩ sk := by
  refine TopCall.keygen_local sg Verifier.image sk plan.tree _ _ ?_
  intro u t inv lv
  show SimRun _ t (Option.map narrow <$> (Top.leaves sk >>= fun ls =>
    Option.map scanFull.pair <$> scanFull.run (triples ls))) _ _
  rw [map_bind]
  have sameStart : initialState (submission Keygen.Image2752.image sg Verifier.image) .keygen sk =
      initialState (submission Keygen.Image2752.image Signer.image Verifier.image) .keygen sk := rfl
  rw [sameStart] at inv
  refine (SimRun.bind (T.leaves u t inv lv) (fun z ls c₁ hz _ => scan_part T hz.2.2)).conseq hm ?_
  rintro w x c ⟨z, ls, c₁, c₂, ⟨b1, y1, _⟩, _, ⟨b2, y2, tm, sv⟩, _, rfl⟩ _
  simp only [ExecCost.add]
  exact ⟨by omega, by omega, tm, sv⟩

/-- The original keygen tie path on the legacy submission. -/
theorem path_of_tie (T : Tie sk)
    (hm : T.mL + (T.mP + (T.mK + T.mR)) ≤
      130 * (T.BL + T.BP + T.BR) + (T.XL + T.XP + T.XR + T.XK)) :
    Keygen.Local (submission Keygen.Image2752.image Signer.image Verifier.image)
      ⟨12, T.BL + T.BP + T.BR, T.XL + T.XP + T.XR + T.XK, 104⟩
      ⟨plan.tree, (0, 0), Alias29.Images.Pk.root⟩ sk :=
  path_of_tie_for_signer Signer.image T hm

/-- The keygen moment bound from the tie and the cycle fit. -/
theorem keygen_moment_of_tie (T : Tie sk)
    (hm : T.mL + (T.mP + (T.mK + T.mR)) ≤
      130 * (T.BL + T.BP + T.BR) + (T.XL + T.XP + T.XR + T.XK))
    (fits : (budgetOf T).bound < CYCLE_LIMIT) :
    images2752.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER := by
  have bound := Keygen.keygen_budget_map (path_of_tie T hm) fits narrow (model sk)
  -- The two submissions share the keygen run, but their honest signers differ.
  rw [Submission.keygenMoment_eq_direct] at bound ⊢
  exact bound

#print axioms Alias29.U2752.Keygen.Local.allowance_budget_map
#print axioms Alias29.U2752.Keygen.keygen_budget_map
#print axioms model
#print axioms scan_part
#print axioms path_of_tie_for_signer
#print axioms path_of_tie
#print axioms keygen_moment_of_tie

end Alias29.U2752.KeygenTie
