import Uniform2754HighSourceOrbitFirstRoleProjection
import Uniform2754HighSourceOrbitFirstRolePlan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {a m : ℕ} {H : Ticket → Prop} {p : ℚ}

theorem unrestricted (lo : 29 ≤ n) (hi : n ≤ 73)
    (e : Exposed k a H) (path : Route n a m p) (endTime : m≤44)
    (A : Bucket n → Prop) (P : Ticket → Bucket n → Prop)
    (keep : ∀ x b,P x b → H x ∧ A b ∧ Event.regular k b x) :
    avg (fun x => probability (P x)) ≤
      probability H * p * probability A := by
  unfold probability
  rw [Paired.swapAvg (fun x b => Masks.ind (P x b)),←Return.avgMultiple]
  apply avgMono
  intro b
  by_cases h : A b
  · rw [show Masks.ind (A b)=1 by simp [Masks.ind,h],mul_one]
    refine le_trans (probMono ?_) (routeUpper b e lo hi path)
    intro x u
    exact ⟨(keep x b u).1,fun j _ hj => (keep x b u).2.2.1 _ (by omega)⟩
  rw [show Masks.ind (A b)=0 by simp [Masks.ind,h],mul_zero]
  have no (x : Ticket) : ¬ P x b := fun u => h (keep x b u).2.1
  simp only [Masks.ind,if_neg (no _),avgConst,le_refl]

theorem forFrame {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {A : Family n}
    {f : FrameOf} {s : Finset Spot} {g : ℤ}
    (lo : 29 ≤ n) (hi : n ≤ 73) (cut : j+1≤44)
    (e : Exposed k (j+1) H) (path : Route n (j+1) 44 p)
    (P : Ticket → Bucket n → Prop)
    (keep : ∀ x b,P x b → H x ∧ history A b ∧
      firstFrame k x j=firstFrame k r j ∧ incident n j i k x y xs b ∧
      licensed f (Event.tapes k b) (j+12) g s) :
    avg (fun x => probability (P x)) ≤
      probability (fun x => H x ∧ firstFrame k x j=firstFrame k r j) * p *
      charge f k (j+12) g (history (markedHistory A xs k r j)) univ s := by
  refine unrestricted lo hi (e.both (frameStable (by omega) k r)) path le_rfl _ P ?_
  intro x b u
  obtain ⟨v,hb,fr,⟨pc,sh⟩,m⟩ := keep x b u
  exact ⟨⟨v,fr⟩,⟨earlier hb fr sh,fromAll m⟩,pc.1.1.1.1.1⟩
#print axioms forFrame
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
