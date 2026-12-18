import Uniform2754HighSourceOrbitFirstRolePhase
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

def flip (t : ℕ) (x : Ticket) := Wide.replace (n:=1) x t (fun _ => !(Event.turn x t))

theorem flipAt (ht : t<46) (x : Ticket) : Event.turn (flip t x) t= !(Event.turn x t) := by
  change (Wide.draw (flip t x)).2.1 ⟨t,ht⟩=_
  simp only [flip,Wide.replace,Equiv.apply_symm_apply,dif_pos (show t≤t ∧ t<t+1 by omega)]

theorem flipTwice (ht : t<46) : Function.Involutive (flip t) := by
  intro x
  apply Wide.draw.injective
  change Wide.draw (Wide.replace (n:=1) (flip t x) t (fun _ => !(Event.turn (flip t x) t)))=_
  rw [flipAt ht,Bool.not_not]
  simp only [flip,Wide.replace,Equiv.apply_symm_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  by_cases z : t ≤ i.val ∧ i.val<t+1
  · simp only [dif_pos z]
    change Event.turn x t=Event.turn x i.val
    rw [show t=i.val by omega]
  simp only [dif_neg z]

theorem endFlip (ht : t<46) (k : Fin 3) (x : Ticket) :
    (Event.path k (flip t x)).site (t+1) = Sibling (Event.path k x) t := by
  rw [Path.follows,Sibling]
  exact congrArg₂ step (Wide.start k x t _ le_rfl ht.le) (flipAt ht x)

theorem alternatePin {H : Ticket → Prop} {a : ℕ} (v : Exposed k a H)
    (lo : a≤t) (ht : t<46) (s : Site) :
    probability (fun x => H x ∧ Sibling (Event.path k x) t=s) ≤
      probability H * (1/2^(min 11 (t+1-a))) := by
  refine le_trans ?_ (pointAfter v (show a≤t+1 by omega) (by omega) s)
  let e : Ticket ≃ Ticket := (flipTwice ht).toPerm
  have eq (P : Ticket → Prop) : probability P=probability (fun x => P (flip t x)) := by
    unfold probability avg
    rw [←Equiv.sum_comp e]
    rfl
  rw [eq (fun x => H x ∧ (Event.path k x).site (t+1)=s)]
  refine probMono fun x u => ⟨v t lo 1 x _ u.1,?_⟩
  rw [endFlip ht]
  exact u.2
#print axioms alternatePin
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
