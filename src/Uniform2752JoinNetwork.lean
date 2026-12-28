import Uniform2752NetworkClash

/-! The two passes together can write up to 43,952 root inputs. Restrict
one selection to each pair of eighths. These 28 groups plus the other
consumers fit the existing network bound. See docs/reduction/JoinTails2752.md. -/

namespace Uniform2752.JoinNetwork
open ShrincsGolfCandidate.Match Uniform2752.Clash Uniform2752.NetworkClash
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Block := Fin 8
abbrev Slot := Block × Fin 5494
abbrev Pair := {p : Block × Block // p.1 < p.2}

theorem pairs : Fintype.card Pair = 28 := by decide +kernel

def pick (p : Pair) (k : Bool × Fin 5494) : Slot :=
  (if k.1 then p.val.1 else p.val.2, k.2)

private theorem together : ∀ i j : Block, ∃ p : Pair,
    (i = p.val.1 ∨ i = p.val.2) ∧ (j = p.val.1 ∨ j = p.val.2) := by
  decide +kernel

theorem covers (x y : Slot) :
    ∃ p : Pair, ∃ a b, pick p a = x ∧ pick p b = y := by
  obtain ⟨p,h,g⟩ := together x.1 y.1
  have lift (z : Slot) (hz : z.1 = p.val.1 ∨ z.1 = p.val.2) :
      ∃ k, pick p k = z := by
    rcases hz with e | e
    · exact ⟨(true,z.2), Prod.ext e.symm rfl⟩
    · exact ⟨(false,z.2), Prod.ext e.symm rfl⟩
  obtain ⟨a,ha⟩ := lift x h
  obtain ⟨b,hb⟩ := lift y g
  exact ⟨p,a,b,ha,hb⟩

variable {Ω P γ : Type} [Fintype P] [Nonempty P] [Fintype γ] [DecidableEq γ]
  (split : Ω ≃ P × (γ → Limb 120)) (seen : P → Slot → γ)

def root (p : Pair) : JoinClash Ω 120 where
  P := P
  γ := γ
  I := Bool × Fin 5494
  split := split
  seen v k := seen v (pick p k)
  small := by simp

def twin (o : Ω) : Prop :=
  ∃ x y, seen (split o).1 x ≠ seen (split o).1 y ∧
    limb (2^64) 120 ((split o).2 (seen (split o).1 y)) =
      limb (2^64) 120 ((split o).2 (seen (split o).1 x))

theorem twin_iff (o : Ω) :
    twin split seen o ↔ ∃ p, (root split seen p).clash o := by
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨p,a,b,rfl,rfl⟩ := covers x y
    exact ⟨p,a,b,h⟩
  · rintro ⟨p,a,b,h⟩
    exact ⟨pick p a,pick p b,h⟩

variable {J : Type} {l : J → ℕ} (rest : (j : J) → JoinClash Ω (l j))

def other (o : Ω) : Prop := twin split seen o ∨ clash rest o

theorem other_le [Fintype Ω] [Fintype J] (small : Fintype.card J ≤ 990)
    (width : ∀ j, l j = 119 ∨ l j = 120) :
    pr (other split seen rest) ≤ 1 / 2^86 := by
  let w : Pair ⊕ J → ℕ := Sum.elim (fun _ => 120) l
  let joins : (i : Pair ⊕ J) → JoinClash Ω (w i)
    | .inl p => root split seen p
    | .inr j => rest j
  have count : Fintype.card (Pair ⊕ J) ≤ 1023 := by
    rw [Fintype.card_sum, pairs]
    omega
  have widths : ∀ i, w i = 119 ∨ w i = 120 := by
    rintro (p|j)
    · exact Or.inr rfl
    · exact width j
  refine (pr_mono ?_).trans (network_collision count widths joins)
  intro o h
  rcases h with h | ⟨j,h⟩
  · obtain ⟨p,hp⟩ := (twin_iff split seen o).mp h
    exact ⟨.inl p,hp⟩
  · exact ⟨.inr j,h⟩

#print axioms covers
#print axioms twin_iff
#print axioms other_le
end
end Uniform2752.JoinNetwork
