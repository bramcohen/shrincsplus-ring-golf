import HeavyRunBase2752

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

theorem integral (p : Path) (a h : ℕ) (y : Site) (e : placed p a h y.val) :
    ∃ z : ℤ, 0 ≤ z ∧ z ≤ size h ∧ same y.val (size h * (p.site a).val + 1024 + z) := by
  obtain ⟨z,hz,eq⟩ := e
  refine ⟨z,by omega,?_,?_⟩
  · unfold size
    exact_mod_cast hz
  unfold same size
  rw [mul_comm]
  exact_mod_cast eq

theorem child_interval (p : Path) (t h : ℕ) (y : Site) (e : placed p (t+1) h y.val) :
    ∃ z : ℤ, 0 ≤ z ∧ z ≤ size h ∧
      same y.val (size h * (2*(p.site t).val+(p.dir t).toNat) + 1024 + z) := by
  obtain ⟨z,lo,hi,g⟩ := integral p (t+1) h y e
  have child : same (p.site (t+1)).val (2*(p.site t).val+(p.dir t).toNat) := by
    rw [p.follows]
    unfold same
    omega
  refine ⟨z,lo,hi,?_⟩
  unfold same at child g ⊢
  rw [g,Int.add_emod,Int.add_emod (size h * _),Int.mul_emod,child,
    ← Int.mul_emod,← Int.add_emod,← Int.add_emod]

theorem split_quarters (b : Bool) (L x z w : ℤ)
    (lo : 1 ≤ L) (hi : L ≤ 128) (l : 0 ≤ x) (u : x ≤ L) (lz : 0 ≤ z) (hz : z ≤ 2*L)
    (e : same (L * (4*w+3*(!b).toNat)+1024+x) (2*L * (2*w+b.toNat)+1024+z)) : False := by
  unfold same at e
  cases b <;> simp at e <;> ring_nf at e <;> omega


end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.integral
#print axioms MarkerTerms.Tips.child_interval
#print axioms MarkerTerms.Tips.split_quarters
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
