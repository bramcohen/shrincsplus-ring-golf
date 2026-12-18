import Alias29PartialWord
import Alias29ContactsPairCutSample
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired PhysicalRanks Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
def completePath (w : Path) (c : Column) : Path :=
  let d := fun i => if i<44 then w.dir i else if i=44 then c.1 else if i=45 then c.2.1 else false
  let s := Nat.rec (motive := fun _ => Site) (w.site 0) (fun j y => step y (d j))
  ⟨s,d,fun _ => rfl⟩
theorem restore (k : Fin 3) (x : Ticket) :
    completePath (routeOf k (draw k x).1) (draw k x).2.2.1 = Event.path k x := by
  have e : (fun i => if i<44 then (routeOf k (draw k x).1).dir i else
       if i=44 then (draw k x).2.2.1.1 else if i=45 then (draw k x).2.2.1.2.1 else false) =
       Event.turn x := by
    funext j
    split
    · exact sameDir _ _ _ (by assumption)
    split
    · subst j;rfl
    split
    · subst j;rfl
    have le : x.1.2.val < 2^j := x.1.2.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Event.turn,Nat.div_eq_of_lt le]
  exact congrArg (fun d : ℕ → Bool => (⟨Nat.rec (motive := fun _ => Site) ((routeOf k (draw k x).1).site 0) (fun j y => step y (d j)),d,fun _ => rfl⟩ : Path)) e
theorem localMiss (k : Fin 3) {n : ℕ} (a : Bucket n) (x : Ticket) (b : Fin 11) (d : Fin 4)
    (e : deepAt (4*b.val+d.val) k n a x) :
    partialNeed b d (Cut.request (Paired.target k x) (HPath k a) b.val (trials k a x))
      (Paired.target k x) (HPath k a) (trials k a x) := by
  have early (i : ℕ) (h : i < 4*b.val+d.val) (m : ¬Paired.covered (Paired.target k x) (HPath k a) (trials k a x) i) :=
    fromImmediate k a x (by omega : i < 44) m ((e.2.2.2.2 i h).resolve_left
      (mt (trialEq k a x (by omega)).mpr m))
  refine ⟨?_,?_,mt (trialEq k a x e.2.1).mp e.2.2.1⟩
  · intro t
    obtain ⟨l,z⟩ := of_decide_eq_true t
    have s := early (4*b.val-1) (by omega) z
    rw [Nat.sub_add_cancel (by omega)] at s
    exact ⟨by omega,s⟩
  intro i _ h
  exact or_iff_not_imp_left.mpr (early i h)
#print axioms restore
#print axioms localMiss
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
