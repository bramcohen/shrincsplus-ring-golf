import Combined
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootPrice
open ShrincsGolfCandidate.CodeW Finset Shared RepairPool Windows Credit Coverage Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000

-- Choice and Pth store by original code-table index. Physical block r
-- reads both leaf bits and word digits from the same slot.
def code (U : ℕ) : ℕ → ℕ
  | 0 => if U=16 then 0 else 2
  | 1 => if U=16 then 2 else 3
  | 2 => 1
  | 3 => if U=16 then 3 else 0
  | r => r

def width (U r : ℕ) := roundL (code U r)

theorem sizes :
    width 16 0 + width 16 1 = 7 ∧ width 32 0 + width 32 1 = 6 ∧
    ∀ U ∈ [16,32], (∑ r ∈ range 4, width U r) = 14 ∧
      (∑ r ∈ range 14, width U r) = 44 ∧
      (∑ r ∈ range 15, width U r) = 46 ∧
      ((List.range 15).map (code U)).Nodup ∧
      ∀ i : Fin 15, i.val ∈ (List.range 15).map (code U) := by decide +kernel

-- Ring reduction at all steps including top. Only the final step of
-- block 13 projects directly into the terminal 512.
def step (U r d x b : ℕ) :=
  (2*x+b) % (if r=13 ∧ d+1=width U r then 512 else 2049)
def through (U : ℕ) (t : Choice) (r o : ℕ) : ℕ → ℕ
  | 0 => o
  | d+1 => step U r d (through U t r o d) (Whole2049.bit t (code U r) d)
def ownerAt (U : ℕ) (t : Choice) : ℕ → ℕ
  | 0 => t.u.val % U
  | r+1 => through U t r (ownerAt U t r) (width U r)
def pos (U : ℕ) (t : Choice) (r d : ℕ) := through U t r (ownerAt U t r) d
def sib (U : ℕ) (t : Choice) (r d : ℕ) :=
  step U r d (pos U t r d) (1 - Whole2049.bit t (code U r) d)
def sent (U : ℕ) (S : Set Choice) (r d x j : ℕ) :=
  ∃ h ∈ S, sib U h r d = x ∧ j ≤ h.digit (code U r) d
def visit (U : ℕ) (S : Set Choice) (r d x : ℕ) :=
  ∃ h ∈ S, pos U h r d = x

inductive Known (U : ℕ) (S : Set Choice) : ℕ → ℕ → ℕ → Prop where
  | seen {r d x} : visit U S r d x → Known U S r d x
  | lower {r x} : r < 14 → Known U S (r+1) 0 x → Known U S r (width U r) x
  | merge {r d x} : r < 14 → d < width U r →
      (∀ b < 2, ¬sent U S r d (step U r d x b) 0 →
        Known U S r (d+1) (step U r d x b)) → Known U S r d x

def passes (U : ℕ) (S : Set Choice) (t : Choice) :=
  (∀ r < 14, ∀ d < width U r, sent U S r d (sib U t r d) (t.digit (code U r) d) ∨
    Known U S r (d+1) (sib U t r d)) ∧
  ∀ d < 3, ∃ h ∈ S, ownerAt U h 14 = ownerAt U t 14 ∧
    (meets 14 d t h ∨ d = 2 ∧ leafSent t h)

variable {U : ℕ}
def label (p : Pth U) (r : ℕ) :=
  if h : code U r < 14 then (p.2 ⟨code U r,h⟩).val else 0

def bits (p : Pth U) : ℕ → ℕ
  | 0 => 0
  | r+1 => bits p r * 2^width U r + label p r

theorem fits (p : Pth U) (r : ℕ) : label p r < 2^width U r := by
  unfold label width
  split
  · exact Fin.isLt _
  · positivity

theorem bitsBound (p : Pth U) (r : ℕ) :
    bits p r < 2^(∑ i ∈ range r, width U i) := by
  induction r with
  | zero => simp [bits]
  | succ r ih =>
    rw [bits,sum_range_succ,pow_add]
    have h := Nat.mul_le_mul_right (2^width U r) ih
    rw [Nat.succ_mul] at h
    have := fits p r
    omega

theorem bit14 (p : Pth U) (cfg : U=16 ∨ U=32) : bits p 4 < 2^14 := by
  have h := bitsBound p 4
  rw [(sizes.2.2 U (by simp [cfg])).1] at h
  exact h

#print axioms sizes
#print axioms bit14
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootPrice
