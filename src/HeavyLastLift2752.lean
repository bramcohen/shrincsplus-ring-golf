import HeavyLastColumn2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open GuardPower.Exchange PhysicalRanks Target.Owners Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Tips
theorem unroll (p : Path) (t d : ℕ) :
    ∃ z : ℤ, 0 ≤ z ∧ z < size d ∧ same (p.site (t+1+d)).val
      (size d * (2*(p.site t).val+(p.dir t).toNat)+z) := by
  obtain ⟨z,l,h,e⟩ := tapeReach p.site p.dir p.follows (t+1) d
  have child : same (p.site (t+1)).val (2*(p.site t).val+(p.dir t).toNat) := by
    rw [p.follows]
    unfold same
    omega
  refine ⟨z,l,h,?_⟩
  unfold same at child e ⊢
  rw [← e,Int.add_emod,Int.mul_emod,child,← Int.mul_emod,← Int.add_emod]

def Tip (p : Path) (t : ℕ) (i : Fin 8) (x : ℤ) (y : Site) :=
  0 ≤ x ∧ x ≤ size i.val ∧ same y.val
    (size i.val * (4*(p.site t).val + 3*(!(p.dir t)).toNat)+1024+x)

theorem upper (i : Fin 8) : size i.val ≤ 128 := by
  unfold size
  exact (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (show i.val ≤ 7 by omega)).trans
    (by norm_num)

theorem marker44 (p : Path) (t : ℕ) (i : Fin 8) (x : ℤ) (y : Site)
    (tip : Tip p t i x y) (date : t+2+i.val = 44)
    (ends : size i.val = 128 → 0 < x ∧ x < size i.val) : At safe (p.site 44) y := by
  obtain ⟨xl,xu,e⟩ := tip
  obtain ⟨z,zl,zu,g⟩ := unroll p t (i.val+1)
  rw [size_succ] at zu g
  rw [show t+1+(i.val+1) = 44 by omega] at g
  refine ⟨_,day44 (p.dir t) _ _ _ (size_pos _) (upper i) xl xu zl zu ends,?_⟩
  unfold same at e g ⊢
  rw [e,Int.add_emod (↑(p.site 44).val : ℤ),g,← Int.add_emod]
  congr 1
  try push_cast
  ring

theorem marker45 (p : Path) (t : ℕ) (i : Fin 8) (x : ℤ) (y : Site)
    (tip : Tip p t i x y) (date : t+2+i.val = 45)
    (far : size i.val = 1 → x = (!(p.dir t)).toNat) : EndTip (p.site 44) y := by
  obtain ⟨xl,xu,e⟩ := tip
  obtain ⟨z,zl,zu,g⟩ := unroll p t i.val
  rw [show t+1+i.val = 44 by omega] at g
  refine ⟨_,day45 (p.dir t) _ _ _ (size_pos _) (upper i) xl xu zl zu far,?_⟩
  unfold same at e g ⊢
  rw [e,Int.add_emod (2*(p.site 44).val : ℤ),Int.mul_emod 2,g,← Int.mul_emod,← Int.add_emod]
  congr 1
  try push_cast
  ring

end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.unroll
#print axioms MarkerTerms.Tips.upper
#print axioms MarkerTerms.Tips.marker44
#print axioms MarkerTerms.Tips.marker45
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
