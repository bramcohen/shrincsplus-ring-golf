import Alias29ContactsRepair
import Alias29Factor
namespace Short2755.Primary.RootGame.Alias29.Contacts
open Finset _root_.Alias29.Transform
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

structure Draw where
  path : Path
  digit : ℕ → ℕ

variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]
variable (d : H → A → Draw) (w : Path)
def assemble (s : H → A) : Tapes H where
  pos j := (d j (s j)).path.site
  dir j := (d j (s j)).path.dir
  follows j := (d j (s j)).path.follows

variable (start : ℕ) (cap : Fin 4 → ℕ)

def offer (j : H) (z : A) (i : Fin 4) :=
  let t := start + i.val
  let π := d j z
  if π.path.site (t+1) = Sibling w t then cap i + 1
  else if step (π.path.site t) (!(π.path.dir t)) = Sibling w t then π.digit t + 1 else 0

def pass (s : H → A) (v : ℕ → ℕ) :=
  ∀ i : Fin 4, Direct (assemble d s) w (fun j => (d j (s j)).digit) v (start+i.val)

omit [DecidableEq H] [Fintype A] in
theorem exactDigits (s : H → A) (v : ℕ → ℕ) (hv : ∀ i : Fin 4, v (start+i.val) ≤ cap i) :
    pass d w start s v ↔ ∀ i : Fin 4, v (start+i.val) < maximum (offer d w start cap) s i := by
  unfold pass
  apply forall_congr'
  intro i
  rw [maximum,Finset.lt_sup_iff]
  simp only [mem_univ,true_and]
  constructor
  · rintro (⟨j,h⟩|⟨j,h,g⟩)
    · refine ⟨j,?_⟩
      simp only [assemble] at h
      simp only [offer,if_pos h]
      exact Nat.lt_succ_of_le (hv i)
    · refine ⟨j,?_⟩
      simp only [assemble] at h
      simp only [offer,if_pos h]
      split
      · exact Nat.lt_succ_of_le (hv i)
      · exact Nat.lt_succ_of_le g
  · rintro ⟨j,e⟩
    simp only [offer] at e
    split at e
    · exact Or.inl ⟨j,by assumption⟩
    split at e
    · exact Or.inr ⟨j,by assumption,Nat.le_of_lt_succ e⟩
    · omega

variable {R : Type} [Fintype R] (v : R → ℕ → ℕ)
def admitted (start : ℕ) (v : R → ℕ → ℕ) (m : Fin 4 → ℕ) : ℕ :=
  (univ.filter (fun a => ∀ i : Fin 4, v a (start+i.val) < m i)).card

theorem coverageTransform (wt : H → A → ℚ) (g : ℕ → ℚ)
    (hd : ∀ j z (i : Fin 4), (d j z).digit (start+i.val) ≤ cap i)
    (hv : ∀ a (i : Fin 4), v a (start+i.val) ≤ cap i) :
    (∑ s : H → A, g (univ.filter (fun a => pass d w start s (v a))).card *
      ∏ j, wt j (s j)) =
    ∑ b ∈ box (fun i => cap i+1),
      coeff (fun i => cap i+1) (fun m => g (admitted start v m)) b *
      ∏ j, row (offer d w start cap) wt b j := by
  have lim (j : H) (z : A) : offer d w start cap j z ≤ fun i => cap i+1 := by
    intro i
    simp only [offer]
    split
    · exact le_rfl
    split
    · exact Nat.succ_le_succ (hd j z i)
    · omega
  refine Eq.trans ?_ (factor _ _ _ lim _)
  apply sum_congr rfl
  intro s _
  have hx (a : R) := exactDigits d w start cap s (v a) (hv a)
  simp only [admitted,hx]
#print axioms coverageTransform
end
end Short2755.Primary.RootGame.Alias29.Contacts
