import Uniform2752FinalPCstDefs
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact Paired.ChainHistory
open scoped Classical BigOperators NNRat
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
theorem kind_eq_center_iff (b : ℕ) (g : Paired.Status) : kind b g = .center ↔ g = .centered := by
 cases g with
 | centered => simp [kind]
 | pending => simp [kind]
 | released a i rad m =>
   simp only [kind, ageKind]
   split_ifs <;> simp
theorem live_iff_centered (g : Paired.Status) : g.live = true ↔ g = .centered := by
 cases g <;> simp [Paired.Status.live]
theorem statusToMix_k {H : Type} [Fintype H] [DecidableEq H] (j : ℕ) (g : H → Paired.Status) :
  (statusToMix j g).k = (univ.filter fun h => g h = .centered).card := by
 have e : (statusToMix j g).k = (univ.filter fun h => kind j (g h) = .center).card := rfl
 rw [e]
 exact congrArg card (filter_congr fun h _ => kind_eq_center_iff j (g h))
theorem count_end_eq {H : Type} [Fintype H] [DecidableEq H] (p : H → Path) (v : Word44) :
  (Reentry.paths p).count ((fromRoute v).cursor 44) =
   (univ.filter fun h => (p h).site 44 = (fromRoute v).site 44).card := by
 rw [card_eq_sum_ones, sum_filter]
 exact sum_congr rfl fun h _ => if_congr Iff.rfl rfl rfl
theorem fullFrom_eleven_iff {H : Type} [Fintype H] [DecidableEq H] (p : H → Path) (v : Word44) :
  Reentry.fullFrom p (fromRoute v) 11 ↔
   (Reentry.paths p).count ((fromRoute v).cursor 44) ≠ 0 := by
 rw [count_end_eq, ← Nat.pos_iff_ne_zero, card_pos]
 constructor
 · intro h
   obtain ⟨j, hj⟩ := h 44 (by norm_num) le_rfl
   exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
 · rintro ⟨j, hj⟩ t h1 h2
   have ht : t = 44 := by omega
   subst ht
   exact ⟨j, (mem_filter.mp hj).2⟩
end
end Uniform2754.ChainDetailed.Product
