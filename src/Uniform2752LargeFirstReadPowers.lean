import Uniform2752LargeFirstReadSchedule

/-! Count only the directions after the arrival turn for incoming
runs. The arrival turn is already in the price per fresh draw or in
the selected exit bit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Rank

theorem read_card (a d : Fin 5) :
    (Retained.readSet a.val d.val).card = min 4 (d.val + 1) - a.val := by
  revert a d
  decide +kernel

theorem word_volume {n : ℕ} (b : Retained.Bits) (a : Fin 5) (x : Draw n) :
    wordPower b a x = 2^(min 4 (readEnd b a x.2 + 1) - a.val) := by
  exact congrArg (fun d : ℕ => 2^d)
    (read_card a ⟨readEnd b a x.2,by have := (readEnd_cut b a x.2).2.1;omega⟩)

end Rank
namespace Tariff

variable (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket) (c : Change) (x : p.History k t c)

def volume (a : Runs t c) : ℕ :=
  let u := p.runPoint k t r c x a
  2^(u.finish - u.start - Sum.elim (fun _ => 0) (fun _ => 1) a)

theorem entry_volume (i : Entries t) :
    p.volume k t r c x (.inl i) =
      Rank.wordPower (targetDirs (Event.path k r) i.1) 0 ((x i.1).2.1 i.2) := by
  rw [Rank.word_volume]
  simp only [volume,runPoint,entryPoint,Rank.entryInterval,Sum.elim_inl,
    Nat.add_sub_cancel_left,Nat.sub_zero]
  rfl

theorem extra_volume (i : Extras t c) :
    p.volume k t r c x (.inr (.inl i)) =
      Rank.wordPower (targetDirs (Event.path k r) i.1)
        ((x i.1).2.2.1 i.2).1.val.succ ((x i.1).2.2.1 i.2).2 := by
  rw [Rank.word_volume]
  simp only [volume,runPoint,extraPoint,Rank.incomingInterval,Sum.elim_inl,Sum.elim_inr,
    Nat.add_sub_add_left,Nat.sub_sub,Fin.val_succ]
  rfl

theorem fixed_volume (i : Fixed c) :
    p.volume k t r c x (.inr (.inr i)) =
      Rank.wordPower (targetDirs (Event.path k r) i.1)
        ((compulsory c i.1).getD 0).succ ((x i.1).2.2.2 i.2) := by
  rw [Rank.word_volume]
  simp only [volume,runPoint,fixedPoint,Rank.incomingInterval,Sum.elim_inr,
    Nat.add_sub_add_left,Nat.sub_sub,Fin.val_succ]
  rfl

#print axioms entry_volume
#print axioms extra_volume
#print axioms fixed_volume
end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
