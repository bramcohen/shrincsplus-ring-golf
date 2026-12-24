import Uniform2753Source
import Uniform2753TreePrice
namespace Uniform2753.Bridge.Tree.Levels
open ShrincsGolfCandidate.Match Uniform2753.Residues
noncomputable section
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

def merge (L R : Plan i n) (m t k : ℕ) (hm : 0 < m)
    (cap : n ≤ 10988) (step : Step i m n t k) : Plan i t :=
  ⟨.join m n t L.shape R.shape,L.scarcity+R.scarcity+k,L.groups+R.groups+1,
   .join L.cert R.cert step,Source.combine L.source R.source
    ⟨cap,fun _ => [],fun _ => [],fun _ => Nat.zero_le _,fun _ => Nat.zero_le _⟩
    (l := if i.val = 0 then 120 else 119) (by split <;> simp) hm t⟩

def full (p : Plan i n) (t : ℕ) (cap : n ≤ 10988 := by decide)
    (fits : t ≤ n*n := by decide) : Plan i t :=
  merge p p 1 t 0 (by decide) cap (by
    intro l _ hm
    rw [autoCost l n t fits]
    simp)

def level (p : Plan i n) (d : Fin 8) (m t : ℕ) (q : Plan i n := p)
    (hm : 0 < m := by decide) (cap : n ≤ 10988 := by decide)
    (lookup : ∀ l, Failed l m n t hm = localRate l i d := by intro; rfl) : Plan i t :=
  merge p q m t 1 hm cap (by
    intro l hl _
    rw [Nat.cast_one,one_mul,lookup]
    exact localBound l hl i d)
#print axioms level
end
end Uniform2753.Bridge.Tree.Levels
