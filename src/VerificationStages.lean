import VerificationWholeRun

/-! Local evidence for the verification path in §3.0.6–7. A boundary
predicate describes only states that continue. The block bound can be
smaller than the stage allowance, including on an early reject or a fault.
An image proof need only supply the local segments and their costs. -/

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Scheme (compBlocks hQuery)

namespace VerifyPlan

/-- The sums and single-call layers confirmed in the discussion of #58. -/
def candidate : VerifyPlan :=
  ⟨fun i => [435,396,434,397].getD i 0, maskBit 6⟩

theorem candidate_counts :
    candidate.digitSum = 1662 ∧ candidate.singles = 2 ∧ candidate.blocks = 2257 ∧
    (∀ i, candidate.leaf i = if i = 0 ∨ i = 3 then 1 else 2) := by decide +kernel

/-- One block per edge, with the short flag shared with the FTS root. -/
def depth (i : Fin 4) (shallow : Nat) := Cycles.h i.val + 1 - shallow

/-- The digest and ring cost one and 544 blocks. Within the remaining
list, either short hypertree path pays for a longer FTS root. -/
theorem candidate_stages (col row : Nat) :
    let a := short 1 col
    let b := short 3 row
    Cycles.ring :: candidate.stages col row =
      [544, 4+a+b, 445, 408-a, 445, 407-b, 3] := by
  obtain ⟨rootEq, ha, hb⟩ := coupled col row
  dsimp only
  rw [stages, rootEq]
  have h1 : candidate.layer 1 (short 1 col) = 408 - short 1 col := by
    change 396 + (10 - short 1 col) + 2 = _
    omega
  have h3 : candidate.layer 3 (short 3 row) = 407 - short 3 row := by
    change 397 + (9 - short 3 row) + 1 = _
    omega
  rw [h1, h3]
  rfl

end VerifyPlan

namespace VerifyStages
abbrev Boundary := MachineState → Prop

/-- The image witness supplies its own block and ordinary bounds. Only
continuing states have to establish the next boundary. -/
structure Stage (image : Image) (pre post : Boundary) (limit : Nat) where
  blocks : Nat
  ordinary : Nat
  fits : blocks ≤ limit
  run : ∀ s, pre s → Segment image post s blocks ordinary

variable {image : Image} {p : VerifyPlan} {i : Fin 4} {shallow col row : Nat}
  {A B C D : Boundary} {b o : Nat}

namespace Stage

/-- If charges depend on the incoming state, expose the stage limit
at the boundary and check the actual bound for each state separately.
This permits a zero-block reject and a full-cost success in one stage. -/
def varying {limit : Nat} (ordinary : Nat)
    (run : ∀ s, A s → ∃ blocks cost, blocks ≤ limit ∧ cost ≤ ordinary ∧
      Segment image B s blocks cost) : Stage image A B limit where
  blocks := limit
  ordinary := ordinary
  fits := le_rfl
  run s hs := by
    obtain ⟨_, _, hb, ho, path⟩ := run s hs
    exact path.weaken hb ho

/-- Reusable obligations for the image routines. The bound on the
chain count may be supplied by a rank decoder for an in-range word.
An earlier exit can use a smaller bound without decoding a word. -/
def chains {n : Nat} (digits : Fin n → Nat)
    (total : (∑ j, digits j) = p.digits i) (hb : b ≤ ∑ j, digits j)
    (run : ∀ s, A s → Segment image B s b o) : Stage image A B (p.digits i) :=
  ⟨b, o, hb.trans_eq total, run⟩

/-- Transport the oracle's one-block or two-block charge to the leaf
allowance. The local segment still has to bound the machine's hashes. -/
def leaf (h : Hash) (first : Bytes 64) (second : BitVec 256 → Bytes 64)
    (hb : b ≤ compBlocks h (hQuery ⟨0, first⟩ >>= fun a =>
      if p.doubled i then hQuery ⟨0, second a⟩ else pure a))
    (run : ∀ s, A s → Segment image B s b o) : Stage image A B (p.leaf i) :=
  ⟨b, o, hb.trans_eq (p.leaf_blocks i h first second), run⟩

def path (hb : b + shallow ≤ Cycles.h i.val + 1)
    (run : ∀ s, A s → Segment image B s b o) :
    Stage image A B (VerifyPlan.depth i shallow) :=
  ⟨b, o, by unfold VerifyPlan.depth; omega, run⟩

def root (hb : b ≤ 4 + VerifyPlan.short 1 col + VerifyPlan.short 3 row)
    (run : ∀ s, A s → Segment image B s b o) : Stage image A B (VerifyPlan.root col row) :=
  ⟨b, o, hb.trans_eq (VerifyPlan.coupled col row).1.symm, run⟩

/-- Compose a layer in execution order. No later witness is applied
when an earlier segment has already halted or faulted. -/
def layer (chains : Stage image A B (p.digits i)) (leaf : Stage image B C (p.leaf i))
    (path : Stage image C D (VerifyPlan.depth i shallow)) :
    Stage image A D (p.layer i shallow) where
  blocks := chains.blocks + (leaf.blocks + path.blocks)
  ordinary := chains.ordinary + (leaf.ordinary + path.ordinary)
  fits := by
    have h := Nat.add_le_add chains.fits (Nat.add_le_add leaf.fits path.fits)
    unfold VerifyPlan.layer
    unfold VerifyPlan.depth at h
    omega
  run s hs := (chains.run s hs).bind fun t ht =>
    (leaf.run t ht).bind path.run

theorem prepend {bs : List Nat} (first : Stage image A B b)
    (tail : ∀ t, B t → Phases image bs t o) :
    ∀ s, A s → Phases image (b :: bs) s (first.ordinary + o) :=
  fun s hs => ⟨B, first.ordinary, o, le_rfl, (first.run s hs).weaken first.fits le_rfl, tail⟩

end Stage

/-- Each layer has separate proof boundaries for the chains, the leaf
fold (including any repeat), and the authentication path. -/
structure Layer (image : Image) (p : VerifyPlan) (i : Fin 4) (shallow : Nat)
    (pre post : Boundary) where
  afterChains : Boundary
  afterLeaf : Boundary
  chains : Stage image pre afterChains (p.digits i)
  leaf : Stage image afterChains afterLeaf (p.leaf i)
  path : Stage image afterLeaf post (VerifyPlan.depth i shallow)

def Layer.stage (x : Layer image p i shallow A B) : Stage image A B (p.layer i shallow) :=
  x.chains.layer x.leaf x.path

/-- Local witnesses after the digest. Both short flags are derived from
the same raw coordinates as the root. The last witness includes the exit. -/
structure Tail (image : Image) (p : VerifyPlan) (col row : Nat) (pre : Boundary) where
  afterRing : Boundary
  afterRoot : Boundary
  after0 : Boundary
  after1 : Boundary
  after2 : Boundary
  after3 : Boundary
  ring : Stage image pre afterRing Cycles.ring
  root : Stage image afterRing afterRoot (VerifyPlan.root col row)
  ht0 : Layer image p 0 0 afterRoot after0
  ht1 : Layer image p 1 (VerifyPlan.short 1 col) after0 after1
  ht2 : Layer image p 2 0 after1 after2
  ht3 : Layer image p 3 (VerifyPlan.short 3 row) after2 after3
  finish : Stage image after3 (fun _ => False) 3

namespace Tail
variable (x : Tail image p col row A)

def ordinary :=
  x.ring.ordinary + (x.root.ordinary + (x.ht0.stage.ordinary +
    (x.ht1.stage.ordinary + (x.ht2.stage.ordinary + (x.ht3.stage.ordinary +
    (x.finish.ordinary + 0))))))

theorem phases :
    ∀ s, A s → Phases image (Cycles.ring :: p.stages col row) s x.ordinary :=
  x.ring.prepend (x.root.prepend (x.ht0.stage.prepend (x.ht1.stage.prepend
    (x.ht2.stage.prepend (x.ht3.stage.prepend
      (x.finish.prepend (fun _ impossible => impossible.elim)))))))

end Tail

/-- Allow the first HASH answer to determine the coordinates and all
later witnesses. The remaining allowance must work for each continuation
but there is no demand for a tail on a branch that already exited. -/
theorem digest {s : MachineState} {rest ordinary : Nat}
    (hb : b ≤ 1) (run : Segment image A s b o)
    (budget : o + rest ≤ ordinary)
    (next : ∀ t, A t → ∃ (col row : Nat) (pre : Boundary) (x : Tail image p col row pre),
      pre t ∧ x.ordinary ≤ rest) :
    CheckedPath image p s ordinary := by
  refine ⟨A, o, rest, budget, run.weaken hb le_rfl, ?_⟩
  intro t ht
  obtain ⟨col, row, _, x, entry, bound⟩ := next t ht
  refine ⟨col, row, ?_⟩
  obtain ⟨post, cost, rem, sum, ring, later⟩ := x.phases t entry
  exact ⟨post, cost, rem, sum.trans bound, ring, later⟩

/-- The per-input statement an image proof has to provide. It makes no
assumption on message, signature, public key, or any oracle answer. -/
def Obligations (image : Image) (p : VerifyPlan) (s : MachineState) (ordinary : Nat) : Prop :=
  ∃ (post : Boundary) (blocks cost rest : Nat),
    blocks ≤ 1 ∧ Segment image post s blocks cost ∧ cost + rest ≤ ordinary ∧
    ∀ t, post t → ∃ (col row : Nat) (pre : Boundary) (x : Tail image p col row pre),
      pre t ∧ x.ordinary ≤ rest

/-- No tail witnesses are needed on a path closed in the digest. -/
theorem closed {s : MachineState} (hb : b ≤ 1)
    (run : Segment image (fun _ => False) s b o) : Obligations image p s o :=
  ⟨_, b, o, 0, hb, run, le_rfl, fun _ h => h.elim⟩

theorem checked {s : Submission}
    (localProof : ∀ input : Input s.sizes .verify,
      Obligations (s.image .verify) p (initialState s .verify input) o) : CheckedVerify s p o := by
  intro input
  obtain ⟨_, _, _, _, hb, run, budget, next⟩ := localProof input
  exact digest hb run budget next

/-- The candidate at the full ordinary-cycle allowance. The image still
has to supply all its local witnesses, including those for malformed inputs. -/
theorem candidate_limits {s : Submission} (hs : s.sizes = size) (ho : o ≤ 256990)
    (localProof : ∀ input : Input s.sizes .verify,
      Obligations (s.image .verify) VerifyPlan.candidate (initialState s .verify input) o) :
    s.VerificationCycles (o + 293410) ∧
    o + 293410 ≤ s.sizes.signature * VERIFICATION_CYCLES_PER_BYTE ∧
    s.VerificationCompressionLimit ∧
    ∀ (h : Hash) (input : Input s.sizes .verify),
      (evalWithAnswerFn h (s.run .verify input)).cycles < CYCLE_LIMIT := by
  have paths : CheckedVerify s VerifyPlan.candidate o := checked localProof
  have result := verify_limits hs paths (by decide +kernel)
    ((cycle_room VerifyPlan.candidate_counts.2.2.1 o).mpr ho)
  have cost : verifyCycles VerifyPlan.candidate o = o + 293410 := by
    rw [verifyCycles, VerifyPlan.candidate_counts.2.2.1]
    rfl
  rwa [cost] at result

#print axioms VerifyPlan.candidate_counts
#print axioms VerifyPlan.candidate_stages
#print axioms Stage.varying
#print axioms Stage.chains
#print axioms Stage.leaf
#print axioms Stage.path
#print axioms Stage.root
#print axioms Stage.layer
#print axioms Stage.prepend
#print axioms Tail.phases
#print axioms digest
#print axioms closed
#print axioms checked
#print axioms candidate_limits
end VerifyStages
end Alias29.U2752

-- rss41002
