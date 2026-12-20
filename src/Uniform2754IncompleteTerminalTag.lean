import Uniform2754IncompleteTerminalTrace
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteEndFold (MDist mpush)

structure FamilyOf (Y : Type) where
  items : Finset Y
  read : Y → Trace
  small : ∀ y ∈ items, (read y).mask < 16

variable {X Y : Type}

def FamilyOf.mass (A : FamilyOf Y) : MDist := distribution A.items A.read

def FamilyOf.more (A : FamilyOf Y) (D : Outcomes X) (tag : Bool) : FamilyOf (X × Y) where
  items := D.items ×ˢ A.items
  read z := (A.read z.2).extend D tag z.1
  small z h := lt_of_le_of_lt Nat.and_le_left (A.small z.2 (mem_product.mp h).2)

def FamilyOf.tagged (A : FamilyOf Y) (D : Bool → Outcomes X) :
    FamilyOf (Σ _ : Bool, X × Y) where
  items := univ.sigma (fun b => (A.more (D b) b).items)
  read z := (A.more (D z.1) z.1).read z.2
  small z h := (A.more (D z.1) z.1).small _ (mem_sigma.mp h).2

theorem FamilyOf.atZero (A : FamilyOf Y) (D : Outcomes X) (M I : ℕ) :
    (A.more D true).mass M I 0 = 0 := by
  unfold mass distribution
  apply sum_eq_zero
  intro z _
  simp [more,Trace.atState,Trace.extend]

theorem FamilyOf.step (A : FamilyOf Y) (D : Bool → Outcomes X) :
    (A.tagged D).mass = mpush (D false).law (D true).law 1 A.mass := by
  funext M I R
  have e : (A.tagged D).mass M I R =
      (A.more (D false) false).mass M I R + (A.more (D true) true).mass M I R := by
    unfold mass distribution
    simp only [tagged,sum_sigma,Fintype.sum_bool]
    exact add_comm _ _
  rw [e,mpush]
  congr 1
  · exact (pushTrace A.items A.read A.small (D false) false M I R (Nat.zero_le _)).symm
  split
  · rename_i pos
    exact (pushTrace A.items A.read A.small (D true) true M I R pos).symm
  rename_i neg
  rw [show R = 0 by omega,A.atZero]

#print axioms FamilyOf.step
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
