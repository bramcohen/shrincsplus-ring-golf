import Uniform2754IncompleteTerminalReframe
import Uniform2754IncompleteGuardRank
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open GuardTile (endOf tile)
variable {x : Ticket} {v : Role}

theorem centerContact (h : (Event.path k x).site 44 = (Event.path k r).site 44) :
    contact k 44 r x ⟨0,0,readBits x 44 2⟩ := by
  obtain ⟨len,ok⟩ := readBitsOk x 44 2
  refine ⟨⟨by dsimp;decide,by dsimp;omega,Or.inl ⟨rfl,rfl⟩⟩,?_,ok⟩
  change (face k 44 r).atSite 0 ((Event.path k x).site 44) 0
  rw [h]
  exact (face k 44 r).zeroSite

theorem supplyTile (c : contact k 44 r x v) (d : Bool) (i : Fin 4)
    (g : Masks.supplies (Event.terminal k x) (Event.terminal k r) i) :
    Masks.supplies (endOf (tile v d) (GuardTile.digit x.2))
      (endOf (GuardTile.start (readBits r 44 2)) (GuardTile.digit r.2)) i := by
  have e : firstContact k 44 r x v := by
    refine ⟨c,fun w hw => ?_,fun w hw _ => ?_⟩ <;>
      rw [uniqueContact (by decide) c hw]
  have a : sameLate (44/4) r.2 r.2 := ⟨rfl,fun _ _ => rfl⟩
  have b : sameLate (44/4) x.2 x.2 := ⟨rfl,fun _ _ => rfl⟩
  exact GuardTile.supply c.1 d ((guardCheckEq e le_rfl i rfl a b).mpr g)

theorem guardTiles {w : s → Role} (g : guards k r b s)
    (c : ∀ i : s, contact k 44 r (b i.val) (w i)) (d : s → Bool) :
    Guard (fun i : s => endOf (tile (w i) (d i)) (GuardTile.digit (b i.val).2))
      (endOf (GuardTile.start (readBits r 44 2)) (GuardTile.digit r.2)) := by
  apply (Masks.splitGuard _ _).mpr
  intro j
  obtain ⟨i,h⟩ := (Masks.splitGuard _ _).mp g j
  exact ⟨i,supplyTile (c i) (d i) j h⟩

#print axioms centerContact
#print axioms guardTiles
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
