import Uniform2754TransportBottomDriverCovered
namespace Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550

variable (m : Width) (pos : Place) (sk : Answer)
    (policy : EnvironmentData → Uniform2754.Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))

abbrev Script := Data → Cursor (Owner m) (Book m) → (Owner m × Coord → Finset Label) →
  List (Probe.Query (Owner m × Coord))

variable (script : Script m) (offset : ℚ)
    (b : Base) (U : Table) (e : Data) (out : Cursor (Owner m) (Book m))

def finish (g : (physicalLayout m pos).Complete b U (control m pos e)
    (empty m) fuel out (pick m pos e)) :=
  let w := physicalLayout m pos
  let d := control m pos e
  let p := w.build (w.menus b U d g) (w.summary b U d g again fs)
  Probe.tally (script e out p.excluded) offset (original p)

def scoreAt :=
  if h : ∃ y, (physicalLayout m pos).Complete b U (control m pos e)
      (empty m) fuel y (pick m pos e) then
    finish m pos fuel again fs script offset b U e h.choose h.choose_spec
  else 0

theorem score_eq (g : (physicalLayout m pos).Complete b U (control m pos e)
    (empty m) fuel out (pick m pos e)) :
    scoreAt m pos fuel again fs script offset b U e =
      finish m pos fuel again fs script offset b U e out g := by
  have h : ∃ y, (physicalLayout m pos).Complete b U (control m pos e)
      (empty m) fuel y (pick m pos e) := ⟨out,g⟩
  rw [scoreAt,dif_pos h]
  have eq := Option.some.inj (h.choose_spec.run.symm.trans g.run)
  subst out
  rfl

def score :=
  scoreAt m pos fuel again fs script offset (base sk U) U (evidence policy U)

variable (T : Table) (h : Success m pos sk policy T fuel out)

set_option linter.constructorNameAsVariable false in
theorem score_part {x : Owner m × Coord → Label}
    (hx : x ∈ box ((physicalLayout m pos).build (menusAt m pos sk policy T fuel out h)
      (studyAt m pos sk policy T fuel out h again fs)).excluded)
    (mem : U ∈ (physicalLayout m pos).historyPart (base sk T) T
      (control m pos (evidence policy T)) h.run again fs x ∩ surroundings T) :
    let E := ((physicalLayout m pos).build (menusAt m pos sk policy T fuel out h)
      (studyAt m pos sk policy T fuel out h again fs)).excluded
    score m pos sk policy fuel again fs script offset U =
      Probe.tally (script (evidence policy T) out E) offset x := by
  intro E
  rw [mem_inter,surroundings_mem] at mem
  obtain ⟨hm,same⟩ := mem
  rw [score,base_eq sk U T same,known_evidence policy U T same]
  let w := physicalLayout m pos
  let b := base sk T
  let d := control m pos (evidence policy T)
  have rd := w.history_reads b T U d h.run again fs (x:=x)
  have hc := w.history_center b T U d h.run again fs (x:=x) hx
  rw [historyPart,part,mem_filter] at rd hc hm
  obtain ⟨g,_⟩ := hc hm
  have sel := w.history_selected b T U d h.run g again fs (rd hm)
  have exc := w.history_excluded b T U d h.run g again fs (x:=x)
  rw [historyPart,part,mem_filter] at exc
  rw [score_eq _ _ _ _ _ _ _ _ _ _ out g,finish]
  rw [sel,← exc hm]
  rfl

#print axioms score_part
end
end Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
