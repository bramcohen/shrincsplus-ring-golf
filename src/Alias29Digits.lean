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
end
end Short2755.Primary.RootGame.Alias29.Contacts
