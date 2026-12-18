import Uniform2754ChainRepairSequence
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
variable {H K : Type}
def relabel (f : H → K) (m : Mark H) : Mark K := ⟨m.i,m.x,f m.key⟩
def remap (f : H → K) (l : Rows H) : Rows K := fun d => (l d).map (relabel f)

theorem sameShape (f : H → K) (l : Rows H) :
    pattern (remap f l)=pattern l ∧
    Reentry.Partial.counts (remap f l)=Reentry.Partial.counts l := by
  constructor
  · funext d; simp only [remap,pattern,List.map_map]; rfl
  funext d; exact List.length_map (relabel f)

def reslot (f : H → K) (l : Rows H) : Slot l → Slot (remap f l) :=
  fun d => ⟨d.1,Fin.cast (congrFun (sameShape f l).2 d.1).symm d.2⟩

theorem rekey (f : H → K) (l : Rows H) (i : Slot l) :
    item (remap f l) (reslot f l i)=relabel f (item l i) := by
  simp only [item,remap,reslot,List.get_eq_getElem,List.getElem_map]; rfl

theorem keysOf {f : H → K} {l : Rows H}
    (h : Function.Injective (fun i : Slot (remap f l) => (item (remap f l) i).key)) :
    Function.Injective (fun i : Slot l => (item l i).key) := by
  rintro ⟨d,i⟩ ⟨e,j⟩ u
  have z := h (a₁:=reslot f l ⟨d,i⟩) (a₂:=reslot f l ⟨e,j⟩) (by
    simp only [rekey,relabel];exact congrArg f u)
  have a : d=e := congrArg Sigma.fst z
  subst e
  exact congrArg (Sigma.mk d) (Fin.ext (congrArg (fun y : Slot (remap f l) => y.2.val) z))

theorem trimRows {T : Finset H} {l : Rows H} (h : ∀ d,∀ m∈l d,m.key∈T) :
    ∃ o : Rows ↥T, l=remap Subtype.val o := by
  let lift := fun m : Mark H => fun e : m.key∈T => (⟨m.i,m.x,⟨m.key,e⟩⟩ : Mark ↥T)
  refine ⟨fun d => (l d).pmap lift (h d),?_⟩
  funext d
  suffices ∀ (L : List (Mark H)) (a : ∀ m∈L,m.key∈T),
      L=(L.pmap lift a).map (relabel Subtype.val) from this _ _
  intro L
  induction L with
  | nil => intro; rfl
  | cons m L ih =>
    intro a
    simp only [List.pmap_cons,List.map_cons]
    exact congrArg (List.cons m) (ih _)
#print axioms trimRows
#print axioms keysOf
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

