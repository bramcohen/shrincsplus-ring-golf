import Uniform2754ChainRepairRerank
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
open PhysicalRanks Paired
variable {H : Type}
structure Sealed (w : Contacts.Path) (a : H → Contacts.Path) (b : Aux)
    (c : H → Aux) (R : Paired.Ranks H) (l : Rows H) (f : Fin 4 → H) : Prop where
  layout : pattern l ∈ Reentry.Partial.layouts (Reentry.Partial.counts l)
  keys : Function.Injective (fun x : Slot l => (item l x).key)
  gaps : ∀ d,Reentry.Partial.counts l d=0 ↔
    ∃ i, Paths.ordinary R.2 (36+d.val) < (Reentry.event (a i) w (36+d.val)).bid
      (Paths.ordinary R.2 (36+d.val)) (stripDigits R.1 i (36+d.val))
  markers : ∀ d,∀ m∈l d,m.i ≤ 8-d.val ∧ m.x≤ size m.i/2 ∧
      markAt (completePath (a m.key) (c m.key)) (completePath w b) (36+d.val) m.i m.x
  active : ∀ i,(∃ d : Fin 8, Reentry.event (a i) w (36+d.val) ≠ .silent) ∨
    (∃ d,∃ m∈l d,m.key=i) ∨ ∃ d,f d=i
  team : ∀ d,Masks.supplies (realize ((a (f d)).site 44) (c (f d))) (realize (w.site 44) b) d

variable {a : H → Contacts.Path} {b : Aux} {c : H → Aux} {R : Paired.Ranks H} {l : Rows H}
    {f : Fin 4 → H}
theorem Sealed.outer (h : Sealed w a b c R l f) (x : Slot l) :
    outerAt (completePath (a (item l x).key) (c (item l x).key)) (completePath w b) 36 x.1.val := by
  obtain ⟨j,u,v⟩ := h.markers x.1 _ (List.get_mem _ x.2)
  have t := size_pos ((l x.1).get x.2).i
  exact ⟨_,by omega,by omega,_,by omega,v⟩

theorem Sealed.hit (h : Sealed w a b c R l f) (x : Slot l) :
    extendedSite (a (item l x).key) (c (item l x).key) (stamped w l x).1=(stamped w l x).2 := by
  obtain ⟨u,_,v⟩ := h.markers x.1 _ (List.get_mem _ x.2)
  rw [markAt,extFrame w b (by omega : 36+x.1.val<44)] at v
  change extendedSite _ _ (36+x.1.val+1+((l x.1).get x.2).i)=_
  rw [←extSite _ _ (by omega)]
  exact locate v.2.2

theorem Sealed.paid {r : H → Run} (h : Sealed w a b c R l f) (runs : ∀ i,Models8 (a i) w (r i)) :
    ∀ d,Reentry.Partial.counts l d=0 ↔ paid8 r R d := by
  intro d
  rw [h.gaps]
  refine exists_congr fun i => ?_
  have eq : Reentry.event (a i) w (36+d.val)=(r i).atSlot d.val := (runs i).2 _ d.isLt
  rw [eq]
#print axioms Sealed.outer
#print axioms Sealed.hit
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

