import Uniform2752Source
import Uniform2752TreePrice
namespace Uniform2752.Reuse.Tree.Levels
open ShrincsGolfCandidate.Match Uniform2752.Residues Uniform2752.Clash
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Each level carries its reference implementation and its cost proof together. -/
structure Plan (i : Fin 3) (n : ℕ) where
  shape : Shape
  scarcity : ℕ
  groups : ℕ
  cert : Cert i shape n scarcity groups
  source : Source shape n

variable {i : Fin 3} {n : ℕ}

def tip (i : Fin 3) (n : ℕ) (pos : 0 < n := by decide) : Plan i n :=
  ⟨.leaf n,0,0,.leaf n,Source.tip n pos⟩

/-- `lw i` is the limb width of tree `i`, `119` or `120` (2,753: `120` for tree `0`, `119` otherwise;
the 2,752 value is a parameter, only the hypothesis `hlw` is used). -/
def merge (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120)
    (L R : Plan i n) (m t k : ℕ) (hm : 0 < m)
    (cap : n ≤ 10988) (step : Step i m n t k) : Plan i t :=
  ⟨.join m n t L.shape R.shape,L.scarcity+R.scarcity+k,L.groups+R.groups+1,
   .join L.cert R.cert step,Source.combine L.source R.source
    ⟨cap,fun _ => [],fun _ => [],fun _ => Nat.zero_le _,fun _ => Nat.zero_le _⟩
    (l := lw i) (hlw i) hm t⟩

def full (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120)
    (p : Plan i n) (t : ℕ) (cap : n ≤ 10988 := by decide)
    (fits : t ≤ n*n := by decide) : Plan i t :=
  merge lw hlw p p 1 t 0 (by decide) cap (by
    intro l _ hm
    rw [autoCost l n t fits]
    simp)

/-- A charged level at depth `d`: the three numbers `m n t` must be the table entries
`moduli i d`, `widths i (d+1)`, `widths i d` of `Uniform2752.JoinTails` (2,753: a `rfl` lookup in a
table of tuples). -/
def level (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120)
    (p : Plan i n) (d : Fin 8) (m t : ℕ) (q : Plan i n := p)
    (hm : 0 < m := by decide) (cap : n ≤ 10988 := by decide)
    (hmd : m = (Uniform2752.JoinTails.moduli i).get d := by decide)
    (hnd : n = (Uniform2752.JoinTails.widths i).get d.succ := by decide)
    (htd : t = (Uniform2752.JoinTails.widths i).get d.castSucc := by decide) : Plan i t :=
  merge lw hlw p q m t 1 hm cap (by
    intro l hl _
    subst hmd hnd htd
    rw [Nat.cast_one,one_mul]
    exact Uniform2752.Residues.reduced_pair (l := l) (hl := hl) (i := i) (d := d))
#print axioms Uniform2752.Reuse.Tree.Levels.tip
#print axioms Uniform2752.Reuse.Tree.Levels.merge
#print axioms Uniform2752.Reuse.Tree.Levels.full
#print axioms Uniform2752.Reuse.Tree.Levels.level
end
end Uniform2752.Reuse.Tree.Levels
