import Uniform2752LargeFirstTapeRecords
import Uniform2752LargeFirstSamples

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Paths Batch Ordering Donor
open _root_.Alias29.Digest (Ticket)
variable {q c m : ℕ}

def tapeDraw (k : Fin 3) (z : Fin 11) (v : Fin q → Tape45 (Event.width k))
    (u : Pool (Option (Fin q)) Ranks) (l : Fin q) : Rank.Draw (Paths.radix z.val) :=
  ⟨u (some l) z,fun i => (bundle45 k v).dir l (4*z.val+i.val)⟩

theorem recover_draw (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (u : Pool (Option (Fin q)) Ranks) (z : Fin 11) :
    (fun l => Rank.drawOf k z (tapeBucket k r v u l)) = tapeDraw k z v u := by
  funext l
  apply Prod.ext
  · exact congrFun (tape_ticket_eq k r (v l) (u (some l))).2 z
  funext i
  exact (tape_ticket_dir k r (v l) (u (some l)) (4*z.val+i.val) (by omega)).symm

theorem tape_eval (k : Fin 3) (r : Ticket) (v : Fin q → Tape45 (Event.width k))
    (u : Pool (Option (Fin q)) Ranks) (z : Fin 11)
    (f : Option (Fin q))
    (hf : ∀ l, f = some l → l ∈ freshSet (sameSite (bundle45 k v) (Event.path k r) z))
    (g : Fin c → Fin q) (ig : Function.Injective g)
    (eg : univ.image g = sameSite (bundle45 k v) (Event.path k r) z 0)
    (a : Fin m → Fin q) (ia : Function.Injective a)
    (ea : univ.image a = additional (freshSet (sameSite (bundle45 k v) (Event.path k r) z)) f)
    (S : Miss) (times : Fin m → ↥S)
    (ht : ∀ i, (times i).val = turn (sameSite (bundle45 k v) (Event.path k r) z) (a i)) :
    let C := sameSite (bundle45 k v) (Event.path k r) z
    let d := tapeDraw k z v u
    Rank.evaluate (Rank.digitsAt z) (Rank.digitsAt z (u none z)) (Rank.dirs k z r)
      S (f.map (turn C))
      ⟨fun i => d (g i),fun i => (times i,d (a i)),Rank.extraDraw d (turn C) f⟩ =
      (tapeMask (bundle45 k v) (Event.path k r) u z,(C 4).card) := by
  have hf' := hf
  have ea' := ea
  have ht' := ht
  rw [← recover_fresh k r v u z] at hf' ea'
  rw [← recover_turn k r v u z] at ht'
  have h := Rank.record_eval k z (rerank k r (u none)) (tapeBucket k r v u)
    f hf' g ig (eg.trans (recover_active k r v u z 0 (by decide)).symm) a ia ea' S times ht'
  have dirs : Rank.dirs k z (rerank k r (u none)) = Rank.dirs k z r := by
    funext i
    exact dir_rerank _ _ _ _ (by omega)
  unfold Rank.recordDraw at h
  rw [recover_draw k r v u z,recover_turn k r v u z,← recover_mask k r v u,
    recover_active k r v u z 4 le_rfl,dirs,Rank.ticketDigits,rank_rerank] at h
  exact h

end Refresh
#print axioms Refresh.recover_draw
#print axioms Refresh.tape_eval
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
