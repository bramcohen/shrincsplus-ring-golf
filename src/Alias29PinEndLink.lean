import Alias29PinEndTable
import Alias29PinEndMark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Paired Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
variable {H : Type} {a : H → Path} {w : Path} {r : Ranks H} {c : H → Column}
    {b : Column} {l : Rows H}
theorem extSite (a : Path) (c : Column) {t : ℕ} (ht : t≤45) :
    (completePath a c).site t=extendedSite a c t := by
  rw [extendedSite]
  split
  · exact unchangedSite _ _ (by omega)
  have e : t=44+1 := by omega
  rw [e,(completePath a c).follows,unchangedSite a c (by decide)]
  rfl
theorem extFrame (w : Path) (b : Column) {t : ℕ} (h : t<44) :
    frame (completePath w b) t = frame w t := by
  have d : (completePath w b).dir t=w.dir t := if_pos h
  rw [frame,frame,Sibling,Sibling,unchangedSite _ _ h.le,d]
theorem extSlot (a w : Path) (c b : Column) {n : ℕ} (h : n<8) :
    slot (completePath a c) (completePath w b) 36 n=slot a w 36 n := by
  have l : 36+n<44 := by omega
  have d (p : Path) (v : Column) : (completePath p v).dir (36+n)=p.dir (36+n) := if_pos l
  simp only [slot,event,unchangedSite _ _ l.le,d]
def letter (w : Path) (d : Fin 8) (z : Tile) : Pin :=
  (36+d.val+1+z.1,target (frame w (36+d.val)) z.1 z.2)
def stamped (w : Path) (l : Rows H) (x : Slot l) := letter w x.1 (forget (item l x))
theorem stampHit (e : exactRows (fun j => completePath (a j) (c j)) (completePath w b) r l)
    (x : Slot l) :
    extendedSite (a (item l x).key) (c (item l x).key) (stamped w l x).1=(stamped w l x).2 := by
  obtain ⟨v,h,_⟩ := halfSmall (e.active x) (List.get_mem _ x.2)
  rw [extFrame w b (by omega : 36+x.1.val<44)] at h
  change extendedSite _ _ (36+x.1.val+1+((l x.1).get x.2).i)=_
  rw [←extSite _ _ (by omega)]
  exact locate h.2.2
#print axioms stampHit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
