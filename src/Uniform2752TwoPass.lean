import Uniform2752Node
namespace Uniform2752.Reuse.Node
open ShrincsGolfCandidate.Match Uniform2752.Residues Uniform2752.Clash
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {Ω : Type} {l : ℕ} {p : ℝ} (j : Node Ω l p)

def evalAt (o : Ω) (x : j.γ) := limb (2^64) l ((j.split o).2 x)
def seenAt (o : Ω) (x : j.γ) := ∃ k, j.seen (j.split o).1 k = x

theorem noTwin (o : Ω) (c : ¬j.clash o) {x y : j.γ} (a : j.seenAt o x)
    (b : j.seenAt o y) (d : y ≠ x) : j.evalAt o y ≠ j.evalAt o x := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨k,rfl⟩ := b
  intro e
  exact c ⟨i,k,d.symm,e⟩

def candidates (o : Ω) (side : Fin j.n → Fin j.n ⊕ Fin j.n) :=
  (List.finRange j.n).map (fun i => j.address (j.split o).1 (side i))

def usable (o : Ω) (side : Fin j.n → Fin j.n ⊕ Fin j.n) (first : List j.γ) :=
  let _ := j.gd
  let xs := j.candidates o side
  lon (((first ++ xs).dedup).map (j.evalAt o)) (xs.map (j.evalAt o))

theorem usable_eq (o : Ω) (side : Fin j.n → Fin j.n ⊕ Fin j.n) (first : List j.γ)
    (h : ∀ x ∈ first, j.seenAt o x) (c : ¬j.clash o) :
    j.usable o side first = (List.finRange j.n).map (j.value o ∘ side) := by
  let _ := j.gd
  let xs := j.candidates o side
  have hs : ∀ x ∈ xs, j.seenAt o x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact j.covers _ _
  have ok : ∀ x ∈ xs.map (j.evalAt o),
      (((first ++ xs).dedup).map (j.evalAt o)).count x = 1 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    apply (count_map_eq_one _ _ (List.nodup_dedup _) a
      (List.mem_dedup.mpr (List.mem_append_right _ ha))).mpr
    intro b hb d
    have seen := (List.mem_append.mp (List.mem_dedup.mp hb)).elim (h b) (hs b)
    exact j.noTwin o c (hs a ha) seen d
  unfold usable lon
  change List.filter _ (xs.map (j.evalAt o)) = _
  rw [List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr (ok x hx))]
  simp only [xs,candidates,List.map_map]
  rfl

def twoPass (o : Ω) (left right : List j.γ) :=
  (prs (fun x y => decide (residue _ j.m j.hm x = residue _ j.m j.hm y))
    (j.usable o Sum.inl left) (j.usable o Sum.inr right)).take j.T

theorem twoPass_eq (o : Ω) (left right : List j.γ)
    (hl : ∀ x ∈ left, j.seenAt o x) (hr : ∀ x ∈ right, j.seenAt o x)
    (c : ¬j.clash o) : j.twoPass o left right = j.selected o := by
  unfold twoPass
  rw [j.usable_eq o _ _ hl c,j.usable_eq o _ _ hr c]
  rfl

/-- `10988` is the largest child width of the 2,752 trees (`Uniform2752.Residues.width_cap`). -/
theorem examined_limit (n : ℕ) (h : n ≤ 10988) :
    2 * (2*n) ≤ 46340 := by omega
#print axioms Uniform2752.Reuse.Node.noTwin
#print axioms Uniform2752.Reuse.Node.usable_eq
#print axioms Uniform2752.Reuse.Node.twoPass_eq
#print axioms Uniform2752.Reuse.Node.examined_limit
end
end Uniform2752.Reuse.Node
