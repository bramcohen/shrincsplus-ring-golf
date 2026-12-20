import Uniform2754IncompletePathBook
import Uniform2754IncompletePathJoined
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
namespace PathBill
open Wave.Cyclic
open _root_.Uniform2754.IncompletePhase

def WindowChecks (n : ℕ) :=
  ∃ u d, Discount.Book n (Reentry.Ordinary2754.cap n) u d ∧
    ∀ t i : ℕ, 1 ≤ t → t ≤ i → i < 44 → i+1-t ≤ 11 → used t ≤ i/4 →
      Wave.window n u (46-(i+1)) (2^(i+1-t)) ≤ tgt n (i+1) (2^(i+1-t))

theorem WindowChecks.localCap (data : WindowChecks n) (lo : 4 ≤ n) (hi : n ≤ 28) :
    LocalCap n := by
  obtain ⟨u,d,book,small⟩ := data
  intro p s t i ht le stop short fresh
  have old (j : ℕ) (hj : 0 < j) (last : j ≤ 45) : (Wave.known p j).card ≤ reach u j := by
    have b := (Discount.covered p (by omega) (Reentry.Ordinary2754.forecast n (by omega) hi).limits book
      (46-j) (by omega) (by omega)).1
    rw [show 46-(46-j)=j by omega] at b
    exact b
  have a := Discount.laterSpan p (n:=46-(i+1)) ⟨s,false⟩ old book.1 (by omega)
    (i+1-t) 0 (2^(i+1-t))
  rw [show 46-(46-(i+1))=i+1 by omega] at a
  simp only [Nat.cast_pow,Nat.cast_ofNat] at a
  exact a.trans (small t i ht le stop short fresh)

#print axioms WindowChecks.localCap
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
