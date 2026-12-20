import Uniform2754IncompleteWaveInnerPool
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
namespace EarlyCut
open Partial

variable {inner : Bool} {d : ℕ} {a : Fin n}

theorem retained (time : horizon inner h) (small : d ≤ 8) (lo : 2+inner.toNat ≤ d)
    (eq : levelOf f p t inner h a = d) :
    ∃ r ≤ d, ∃ x, present f p t inner h r x a ∧ tier inner r x = d ∧ x < size r := by
  have long : 10 ≤ h := by unfold horizon at time; omega
  unfold levelOf at eq
  split at eq
  next u =>
    have hit := u.choose_spec
    refine ⟨u.choose.1,?_,u.choose.2,hit,eq,?_⟩
    · unfold tier at eq
      split_ifs at eq <;> omega
    rcases presentEdge time hit with e | e
    · exact e
    unfold tier at eq
    split_ifs at eq <;> omega
  omega

def siteAt (p : Tapes (Fin n)) (w : Path) (B i : ℕ) (inner : Bool) (r : ℕ) (x : ℤ)
    (a : Fin n) :=
  present (Partial.frame w (B+i-1)) p (B+i) inner (depthAt inner (B+i)) r x a

def siteTest (p : Tapes (Fin n)) (w : Path) (B : ℕ) : Fits n
  | .central i inner date, X => date = B+i ∧
      ∃ a, X = {a} ∧ ∃ r ≤ inner.toNat, siteAt p w B i inner r inner.toNat a
  | .band i inner j _ m, X => X.card = m ∧ ∀ a ∈ X,
      ∃ r ≤ j, ∃ x, siteAt p w B i inner r x a ∧ tier inner r x = j ∧ x < size r

theorem keepInner {w : Path} {B i : ℕ} (out : siteAt p w B i false 0 0 a)
    (j : ℕ) (wt : _root_.Uniform2754.IncompleteSlots.Weight) (X : Finset (Fin n))
    (ok : siteTest p w B (.band i true j wt X.card) X) : Disjoint X {a} := by
  rw [disjoint_singleton_right]
  intro m
  obtain ⟨_,_,_,v,_,_⟩ := ok.2 a m
  exact innerApart out.2.1 v

#print axioms retained
#print axioms keepInner
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
