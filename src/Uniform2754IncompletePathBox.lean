import Uniform2754IncompletePathChain
import Uniform2754IncompletePrefixBill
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
open _root_.Uniform2754.IncompleteRows (Row rate)
open _root_.Uniform2754.IncompletePath (path)
variable {k : Fin 3} {v : Box n}

def prior (v : Box n) (k : Fin 3) (t : ℕ) (z : Sample n) :=
  v.Q z.2 ∧ v.helpers k t z.1

structure Ready (v : Box n) (k : Fin 3) (t : ℕ) : Prop where
  bits : Exposed k t v.Q
  target : loose (used t) v.Q
  helpers : ∀ j, loose (used t) (v.H j)

theorem Ready.past (m : Ready v k t) : Past k t (prior v k t) := by
  constructor
  · exact fun _ a h l x b z => ⟨m.bits a h l x b z.1,z.2⟩
  intro x y b c tx tb ux ub z
  exact ⟨m.target x y tx ux z.1,fun j =>
    freeHeld (k:=k) (f:=v.f) (t:=t+11) (g:=v.g) v.D m.helpers j _ _ (tb j) (ub j) (z.2 j)⟩

theorem priorMass (v : Box n) (k : Fin 3) (t : ℕ) :
    probability (prior v k t) = probability v.Q * probability (v.helpers k t) := by
  have eq (b : Bucket n) (x : Ticket) : Masks.ind (prior v k t (b,x)) =
      Masks.ind (v.helpers k t b) * Masks.ind (v.Q x) := by
    by_cases h : v.Q x <;> simp [prior,Masks.ind,h]
  rw [probability,avgProd]
  simp_rw [eq,avgTimes]
  unfold probability
  rw [←avgTimes]
  exact congrArg avg (funext fun b => mul_comm _ _)

theorem boxBound (A : Row t) (m : Ready v k t) (price : PaidAt k n t (path n t)) :
    (v.weight : ℚ) * probability (v.hits k t) ≤
      v.mass k t * (rate A.windows A.roots A.rho n t 0 .path : ℚ) := by
  have b := price _ m.past
  rw [priorMass] at b
  have h : probability (v.hits k t) ≤ probability (joint k (prior v k t)) :=
    probMono (fun _ z => ⟨z.2,z.1⟩)
  refine (mul_le_mul_of_nonneg_left (h.trans b) (by positivity : (0:ℚ) ≤ v.weight)).trans ?_
  simp only [Box.mass,rate,if_true,val]
  push_cast
  exact le_of_eq (by ring)

#print axioms boxBound
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
