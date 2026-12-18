import Uniform2754ChainRepairGapPacket
import Uniform2754ChainRepairGapPatch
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


namespace Forest
open Paired Paired.Forest
variable {A : Fin n → Finset (Core k)} {j : ℕ} {M : Fin n → ℚ} {g : Fin n → Status}
    {d : Fin n → ℤ} {z : Fin n}

theorem Packet.changeTarget (p : Packet k A w j M g d z)
    (h : Paired.Forest.Prefix (j+1) w a) : Packet k A a j M g d z := by
  refine ⟨fun i => ?_,?_,p.unique,p.tag⟩
  · have f := p.stage i
    refine ⟨f.closed,f.size,?_,?_,?_⟩
    · rw [←h.1 _ le_rfl];exact f.live
    · rw [←h.1 0 (by omega)];exact f.virgin
    intro b l rad m eq
    obtain ⟨t,u,v,o,k⟩ := f.freed b l rad m eq
    refine ⟨t,u,v,fun y hy => ?_,k⟩
    unfold Released
    rw [←h.1 _ (by omega)]
    exact o y hy
  intro i b l rad m eq
  have e := ((p.stage i).freed b l rad m eq).2.1
  unfold releaseFrame
  rw [←h.1 _ (by omega),←h.2 _ (by omega)]
  exact p.priced i b l rad m eq

theorem samePrefix {t : ℕ} (u : Core k) (r : Ticket) (ht : t ≤ 44)
    (l : (draw k r).1.1=u.1) (e : ∀ i : Fin 44,i.val<t → (draw k r).1.2 i=u.2 i) :
    Paired.Forest.Prefix t (routeOf k u) (Event.path k r) := by
  have m : patchCore t u (draw k r).1=(draw k r).1 := by
    refine Prod.ext l.symm ?_
    funext i
    simp only [patchCore]
    split
    · exact (e i (by assumption)).symm
    rfl
  have f := patchPrefix t u (draw k r).1
  rw [m] at f
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · rw [f.1 i hi,drawSite _ _ _ (by omega)]
  rw [f.2 i hi,sameDir _ _ _ (by omega)]
  rfl
#print axioms Packet.changeTarget
#print axioms samePrefix
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

