import Alias29Cycles
import Uniform2754ImagesSize

/-! The Alias29 verification envelope with separate path lengths and leaf costs.
This is a model of the inherited geometry. No private parameters are assumed. -/

namespace Alias29.U2752

/-- In layer order HT0 through HT3. A doubled leaf costs one extra block. -/
structure VerifyPlan where
  digits : Fin 4 → Nat
  doubled : Fin 4 → Bool

namespace VerifyPlan

def digitSum (p : VerifyPlan) := p.digits 0 + p.digits 1 + p.digits 2 + p.digits 3

def leaf (p : VerifyPlan) (i : Fin 4) := if p.doubled i then 2 else 1

def singles (p : VerifyPlan) :=
  [p.doubled 0, p.doubled 1, p.doubled 2, p.doubled 3].count false

/-- The two short-path flags. Cycles.deep counts pairs of leaves.
The column is at HT1 and the row at HT3 (Alias29RingInvocation.height). -/
def short (i : Fin 4) (index : Nat) : Nat := if 2 * Cycles.deep i.val ≤ index then 1 else 0

/-- The case split in Alias29FieldMeta.height, including arbitrary raw coordinates. -/
def root (col row : Nat) :=
  if col < 960 then (if row < 312 then 4 else 5) else (if row < 312 then 5 else 6)

theorem coupled (col row : Nat) :
    root col row = 4 + short 1 col + short 3 row ∧
    short 1 col ≤ 1 ∧ short 3 row ≤ 1 := by
  unfold short root
  rw [show 2 * Cycles.deep (1 : Fin 4).val = 960 by decide,
      show 2 * Cycles.deep (3 : Fin 4).val = 312 by decide]
  repeat' split
  all_goals omega

/-- Independent check against the public path serializer. The leading nonzero
fields describe the FTS path. The other fields lose exactly the same number
of slots that it gains. The serializer establishes only the slot counts. -/
theorem wire_paths : ∀ a b : Fin 2,
    let path := U2754.Images.Format.path a.val b.val
    (path.takeWhile (· != 0)).length = 4 + a.val + b.val ∧
    (path.dropWhile (· != 0)).length = 32 - a.val - b.val := by decide +kernel

/-- Cycles.h stops at the parents. Include the last edge on a deep path. -/
def layer (p : VerifyPlan) (i : Fin 4) (shallow : Nat) :=
  p.digits i + (Cycles.h i.val + 1 - shallow) + p.leaf i

/-- After the initial query and ring, allocate the FTS root, four layers
and the remaining three blocks of Cycles.verification. Staying within these
budgets on out-of-range indices must be checked on the image. -/
def stages (p : VerifyPlan) (col row : Nat) : List Nat :=
  [root col row, p.layer 0 0, p.layer 1 (short 1 col),
   p.layer 2 0, p.layer 3 (short 3 row), 3]

/-- The full allowance with the short-path terms cancelled. -/
def blocks (p : VerifyPlan) :=
  1 + Cycles.ring + 41 + p.digitSum + p.leaf 0 + p.leaf 1 + p.leaf 2 + p.leaf 3 + 3

theorem total (p : VerifyPlan) (col row : Nat) :
    1 + Cycles.ring + (p.stages col row).sum = p.blocks := by
  obtain ⟨h, ha, hb⟩ := coupled col row
  simp only [stages, layer, List.sum_cons, List.sum_nil, blocks, digitSum,
    show Cycles.h (0 : Fin 4).val = 8 by decide, show Cycles.h (1 : Fin 4).val = 9 by decide,
    show Cycles.h (2 : Fin 4).val = 8 by decide, show Cycles.h (3 : Fin 4).val = 8 by decide]
  omega

/-- Applying the shallow test also to HT0 and HT2 cannot raise the model
total, even for raw indices beyond those two full trees. No range check
or rejection is assumed in this arithmetic. -/
theorem raw_bound (p : VerifyPlan) (x₀ col x₂ row : Nat) :
    1 + Cycles.ring + root col row +
      p.layer 0 (short 0 x₀) + p.layer 1 (short 1 col) +
      p.layer 2 (short 2 x₂) + p.layer 3 (short 3 row) + 3 ≤ p.blocks := by
  have bound (i : Fin 4) (x : Nat) : p.layer i (short i x) ≤ p.layer i 0 := by
    unfold layer
    omega
  have h := p.total col row
  simp only [stages, List.sum_cons, List.sum_nil] at h
  have h₀ := bound 0 x₀
  have h₂ := bound 2 x₂
  omega

theorem accounting (p : VerifyPlan) : p.blocks + p.singles = 597 + p.digitSum := by
  have h : ∀ a b c d : Bool,
      (if a then 2 else 1) + (if b then 2 else 1) + (if c then 2 else 1) +
      (if d then 2 else 1) + [a,b,c,d].count false = 8 := by decide +kernel
  have := h (p.doubled 0) (p.doubled 1) (p.doubled 2) (p.doubled 3)
  unfold blocks singles leaf Cycles.ring
  omega

theorem fits_iff (p : VerifyPlan) :
    p.blocks ≤ 2257 ↔ p.digitSum ≤ 1660 + p.singles := by
  have := p.accounting
  omega

/-- Comparing envelopes at the same layer sum. No assertion about which plan
is used by the 2,752-byte candidate. -/
theorem at_1662 (p : VerifyPlan) (hd : p.digitSum = 1662) :
    (p.blocks = 2257 ↔ p.singles = 2) ∧ (p.blocks = 2259 ↔ p.singles = 0) := by
  have := p.accounting
  omega

/-- Read the repeat bit as in Alias29TreeDoubleRun.mask_bit. A set bit
means a second one-block call in Alias29TreeDouble.leafFinM. -/
def maskBit (mask : Nat) (i : Fin 4) : Bool :=
  (BitVec.ofNat 64 mask >>> ((BitVec.ofNat 64 i.val).toNat % 64)) &&& 1#64 == 1#64

/-- The all-double schedule in Alias29TreeDouble.DBL and Alias29Cycles. -/
def original : VerifyPlan :=
  ⟨fun i => [435,396,435,396].getD i 0, maskBit 15⟩

/-- Exact match to the old expression, before applying its inequality. -/
theorem original_cost (col row : Nat) :
    let a := short 1 col
    let b := short 3 row
    1 + Cycles.ring + (4+a+b) + (435+396+435+396+9+(10-a)+9+(9-b)+4+4+3) =
      original.blocks ∧ original.blocks = 2259 := by
  obtain ⟨_, ha, hb⟩ := coupled col row
  have h : original.blocks = 2259 := by decide +kernel
  dsimp only
  rw [h]
  unfold Cycles.ring
  omega

/-- The public 2,753 fallback in docs/archive/Uniform2753Frozen.md. -/
def fallback : VerifyPlan :=
  ⟨fun i => [436,396,434,397].getD i 0, maskBit 6⟩

theorem crosscheck :
    (∀ i, original.leaf i = 2 ∧ fallback.leaf i = if i = 0 ∨ i = 3 then 1 else 2) ∧
    fallback.blocks = 2258 ∧
    ({ original with doubled := fallback.doubled } : VerifyPlan).blocks = 2257 := by
  decide +kernel

#print axioms coupled
#print axioms wire_paths
#print axioms total
#print axioms raw_bound
#print axioms accounting
#print axioms fits_iff
#print axioms at_1662
#print axioms original_cost
#print axioms crosscheck
end VerifyPlan
end Alias29.U2752
