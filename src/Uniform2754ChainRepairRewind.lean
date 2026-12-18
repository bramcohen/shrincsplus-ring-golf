import Uniform2754ChainRepairReplay
import Uniform2754ChainRepairCharges
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
def bitAt (a : Tape) (t : ℕ) := a ⟨45-t,by omega⟩
def motion (a : Tape) (x : Site) : ℕ → Site
  | 0 => x
  | t+1 => step (motion a x t) (bitAt a t)
def through (a : Tape) (x : Site) : Contacts.Path :=
  ⟨motion a x,bitAt a,fun _ => rfl⟩

theorem moveInjective (b : Bool) : Function.Injective fun x => step x b := by
  intro x y e
  have h := childInjective (eqChild _ _ _ _ e)
  unfold Geometry.same at h
  exact Fin.ext (by omega)

theorem travel (a : Tape) (t : ℕ) : Function.Bijective (fun x => motion a x t) := by
  apply Finite.injective_iff_bijective.mp
  induction t with
  | zero => exact fun _ _ h => h
  | succ t ih => exact fun _ _ h => ih (moveInjective (bitAt a t) h)

def backward (a : Tape) (t : ℕ) (x : Site) :=
  (Equiv.ofBijective (fun y => motion a y t) (travel a t)).symm x

theorem right (a : Tape) (t : ℕ) (x : Site) :
    (through a (backward a t x)).site t = x :=
  (Equiv.ofBijective (fun y => motion a y t) (travel a t)).apply_symm_apply x

def start (B : ℕ) (a : Tape) (v : Role) := backward a (B+v.lag) (siteAt v.offset)
def simulated (B : ℕ) (a : Tape) (v : Role) := through a (start B a v)

variable {v : Role} {s : Site} {a : Tape} {t : ℕ}

theorem turnSame (r : tracks k s B v x) (hit : exposes v.bits a ≠ 0)
    (lo : B+v.lag≤t) (hi : t<46) :
    bitAt a t=(Event.path k x).dir t := by
  have len := r.1
  have m : 45-t<v.bits.reverse.length := by rw [List.length_reverse];omega
  have u := forced hit _ m (by omega)
  rw [List.getElem_reverse] at u
  have e : v.bits.length-1-(45-t)=t-(B+v.lag) := by omega
  rw [←r.dir lo hi,turnAt,direction,List.getElem?_eq_getElem (by omega),Option.getD_some]
  unfold bitAt
  simpa only [e] using u.symm

theorem siteSame (r : tracks k s B v x) (hit : exposes v.bits a ≠ 0)
    (lo : B+v.lag≤t) (hi : t≤46) :
    (simulated B a v).site t=normal s B t ((Event.path k x).site t) := by
  induction t,lo using Nat.le_induction with
  | base =>
    rw [←r.pos le_rfl hi,simulated,start,right,loc,tsub_self,walk]
  | succ t l ih =>
    rw [Contacts.Path.follows,Contacts.Path.follows (Event.path k x),normalStep _ (by omega),
      ih (by omega)]
    exact congrArg _ (turnSame r hit l (by omega))
#print axioms siteSame
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

