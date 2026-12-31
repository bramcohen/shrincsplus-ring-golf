import Counts
import Ledger
open ShrincsGolfCandidate.CodeW
namespace Whole2049
attribute [local instance 10] Classical.propDecidable
def next (r x : ℕ) := x % (if 1 ≤ r ∧ r ≤ 12 then 2049 else 512)
-- Intermediate top nodes have distinct labels. A middle step reduces
-- immediately. Round 13 reduces its last step directly into 512.
def step (r d x b : ℕ) :=
  if d+1 = roundL r then next r (2*x+b)
  else if 2 ≤ r then (2*x+b)%2049 else 2*x+b
def bit (t : Choice) (r d : ℕ) := t.leaf r / 2^(roundL r - (d+1)) % 2
def through (t : Choice) (r o : ℕ) : ℕ → ℕ
  | 0 => o
  | d+1 => step r d (through t r o d) (bit t r d)
def ownerAt (U : ℕ) (t : Choice) : ℕ → ℕ
  | 0 => t.u.val % U
  | r+1 => through t r (ownerAt U t r) (roundL r)
def pos (U : ℕ) (t : Choice) (r d : ℕ) := through t r (ownerAt U t r) d
theorem boundary (U r : ℕ) (t : Choice) :
    ownerAt U t (r+1) = pos U t r (roundL r) := by rw [ownerAt]; rfl
def sib (U : ℕ) (t : Choice) (r d : ℕ) :=
  step r d (pos U t r d) (1 - bit t r d)
def sent (U : ℕ) (S : Set Choice) (r d x j : ℕ) :=
  ∃ h ∈ S, sib U h r d = x ∧ j ≤ h.digit r d
def visit (U : ℕ) (S : Set Choice) (r d x : ℕ) :=
  ∃ h ∈ S, pos U h r d = x

-- A computed child may use a disclosed chain endpoint. To recover
-- an intermediate chain value, the opening must pass its digit check.
inductive Known (U : ℕ) (S : Set Choice) : ℕ → ℕ → ℕ → Prop where
  | seen {r d x} : visit U S r d x → Known U S r d x
  | lower {r x} : r < 14 → Known U S (r+1) 0 x → Known U S r (roundL r) x
  | merge {r d x} : r < 14 → d < roundL r →
      (∀ b < 2, ¬sent U S r d (step r d x b) 0 →
        Known U S r (d+1) (step r d x b)) → Known U S r d x

theorem grow {U r d x : ℕ} {S T : Set Choice} (h : S ⊆ T) (a : Known U S r d x) : Known U T r d x := by
  induction a with
  | seen hv => obtain ⟨z,hz,e⟩ := hv; exact .seen ⟨z,h hz,e⟩
  | lower hr _ ih => exact .lower hr ih
  | merge hr hd all ih =>
    refine .merge hr hd ?_
    intro b hb no
    apply ih b hb
    rintro ⟨z,hz,e⟩
    exact no ⟨z,h hz,e⟩

def full (U : ℕ) (S : Set Choice) (t : Choice) :=
  (∀ r < 14, ∀ d < roundL r, sent U S r d (sib U t r d) (t.digit r d) ∨
    Known U S r (d+1) (sib U t r d)) ∧
  ∀ d < 3, ∃ h ∈ S, ownerAt U h 14 = ownerAt U t 14 ∧
    (meets 14 d t h ∨ d = 2 ∧ leafSent t h)

theorem mono {U t} {S T : Set Choice} (h : S ⊆ T) (a : full U S t) : full U T t := by
  constructor
  · intro r hr d hd
    rcases a.1 r hr d hd with ⟨z,hz,e⟩ | g
    · exact .inl ⟨z,h hz,e⟩
    · exact .inr (grow h g)
  · intro d hd
    obtain ⟨z,hz,e⟩ := a.2 d hd
    exact ⟨z,h hz,e⟩

-- Exactly the local sibling-to-leaf path test used by the shared kernel.
def body (U : ℕ) (S : Set Choice) (t : Choice) :=
  ∀ r, 2 ≤ r → r ≤ 12 → ∀ d < 3, ∀ y < 8,
    agr 3 d (t.leaf r) y → ¬agr 3 (d+1) (t.leaf r) y →
    ∃ j, d ≤ j ∧ j < 3 ∧
      let x := (ownerAt U t r * 2^(j+1) + y / 2^(2-j)) % 2049
      visit U S r (j+1) x ∨ sent U S r j x (if j=d then t.digit r d else 0)
def main (U : ℕ) (S : Set Choice) (t : Choice) := full U S t ∧ body U S t
def repair (U : ℕ) (S : Set Choice) (t : Choice) := full U S t ∧ ¬body U S t
abbrev Event := ℕ → Set Choice → Choice → Prop
noncomputable def mass (p : Event) (U q : ℕ) :=
  avgSig q (fun S => umean Choice fun t => if p U S t then (1:ℚ) else 0)
theorem splitMass (U q : ℕ) : mass full U q = mass main U q + mass repair U q := by
  unfold mass avgSig
  rw [← umean_add]
  apply umean_congr
  intro H
  rw [← umean_add]
  apply umean_congr
  intro t
  by_cases b : body U (Set.range H) t <;> simp [main,repair,b]
theorem empty (U : ℕ) : mass full U 0 = 0 := by
  have e (H : Fin 0 → Choice) (t : Choice) : ¬full U (Set.range H) t := by
    intro a
    obtain ⟨_,⟨i,_⟩,_⟩ := a.2 0 (by decide)
    exact Fin.elim0 i
  simp only [mass,avgSig,e,if_false,umean,Finset.sum_const_zero,zero_div]
theorem mainLe (U q : ℕ) : mass main U q ≤ mass body U q := by
  apply umean_mono
  intro H
  apply umean_mono
  intro t
  exact Aligned.indicator And.right
theorem q30 (U : ℕ)
    (kernel : mass body U 30 * 2^184 ≤ 39336314665156954673012702467921 +
        7194688249008254921 + 8275274480879521) :
    mass full U 30 ≤ 39336314665164157636536191602363 / 2^184 + mass repair U 30 := by
  rw [splitMass]
  refine add_le_add ?_ le_rfl
  exact (mainLe U 30).trans (by linarith)
#print axioms mono
#print axioms splitMass
#print axioms empty
#print axioms q30
end Whole2049
