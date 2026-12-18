import Uniform2754ChainRepairReturn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {X : Type} [DecidableEq X] {p : X → Path} {w : Path} {A V : Finset X}
    {i j n t : ℕ} {M : ℚ} {y : Site}

def tenthLag (i j n : ℕ) := min (if (0:ℤ) ∈ options 8 j n then 9 else 10) (44-(i+1))
def tenth (i j n : ℕ) := (2:ℚ)^j / 2^tenthLag i j n
structure Single (p : X → Path) (w : Path) (A : Finset X) (i j n : ℕ) (M : ℚ) : Prop where
  edge : Club p w A i j M
  kept : ∀ x ∈ A, inGroup (p x) w i 8 j n

namespace Single
variable (u : Single p w A i j n M)
include u
theorem costNN : 0 ≤ M * tenth i j n :=
  mul_nonneg u.edge.low (by unfold tenth;positivity)

theorem reuse (stop : t≤44) (av : V ⊆ A)
    (dest : ∀ a ∈ V,(p a).site t=y)
    (ret : ∀ a ∈ V,laterSite (p a) w i t ∨ t=44) :
    Sparse p blank V t (M*tenth i j n) := by
  rcases V.eq_empty_or_nonempty with z|⟨a,ha⟩
  · intro T st _
    have e : T=∅ := eq_empty_of_forall_notMem (fun x hx => by have := st hx;simp [z] at this)
    rw [e,card_empty,Nat.cast_zero,zero_mul]
    exact u.costNN
  have l := u.edge.first
  have h := u.edge.width
  have time : i+1+tenthLag i j n ≤ t := by
    rcases ret a ha with r|r
    · obtain ⟨x,m,e⟩ := u.kept a (av ha)
      obtain ⟨b,c⟩ := mem_Icc.mp (mem_filter.mp m).1
      have pos := size_pos j
      have hh : markAt (p a) w i j x := by
        refine ⟨b,by omega,?_⟩
        change (frame w i).atSite j ((p a).site (i+1+j)) (1024+x)
        rw [e];exact atTarget ..
      obtain ⟨a1,a2⟩ := delay hh (by omega) h r
      unfold tenthLag
      split
      · omega
      rename_i g
      by_contra! bad
      exact g (a2 (by omega) ▸ m)
    unfold tenthLag;omega
  have bound : 8 ≤ tenthLag i j n ∧ tenthLag i j n ≤ 10 := by
    unfold tenthLag;split <;> omega
  exact outerPrice (j:=j) (lag:=tenthLag i j n) (by omega) stop u.edge.hit u.edge.one av dest
    (by omega) (by omega)
#print axioms reuse
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
