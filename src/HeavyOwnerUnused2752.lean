import HeavyOwnerLegs2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

open Donor
variable (x : Core k) (S : Finset (Fin q)) (i : Fin q)
  (tested : Bool) (W : Finset (Tape k))

def fixed (u v : ℕ) (U : Finset (Tape k)) :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ t, u ≤ t → t < v → (path k a).dir t = (path k b).dir t

theorem run_cap (hi : i ∈ S) (sub : W ⊆ supportSet k x S i)
    (u : ℕ) (hd : u ≤ tapeHorizon tested) (hf : fixed k 0 u W) :
    TapeCap (path k) (μ k S i) (fun _ => ()) W (tapeHorizon tested) u (1/2^u) := by
  have h := tape_advance (center_cap k x S i tested hi) sub (Nat.zero_le _) hd
    (fun _ => ()) {()} (fun _ _ => mem_singleton_self _)
    (fun a ha b hb _ => ⟨rfl,hf a ha b hb⟩)
  simpa only [card_singleton,Nat.cast_one,Nat.sub_zero,one_mul] using h

theorem off (hi : i ∉ S) (sub : W ⊆ supportSet k x S i) (a : Tape k) (ha : a ∈ W) :
    a.1.1 ≠ x.1 := fun e => hi ((mem_filter.mp (sub ha)).2.mp e)

theorem unused (hi : i ∉ S) (sub : W ⊆ supportSet k x S i) :
    ∑ a ∈ W, μ k S i a ≤ 1 := by
  let V := (univ : Finset (Fin (Event.width k))).erase x.1
  have mem : ∀ a ∈ W, a.1.1 ∈ V := fun a ha =>
    mem_erase.mpr ⟨off k x S i W hi sub a ha,mem_univ _⟩
  rw [← sum_fiberwise_of_maps_to mem]
  refine le_trans (b:=∑ _ ∈ V, 1 / ((Event.width k-1 : ℕ) : ℚ)) ?_ ?_
  · refine sum_le_sum fun y _ => ?_
    apply tape_total (p:=path k) (D:=45) (t:=0)
    intro U hU same
    refine outside_cap k x S i false hi U (hU.trans ((filter_subset _ _).trans sub)) ?_
    intro a ha b hb
    exact ⟨(mem_filter.mp (hU ha)).2.trans (mem_filter.mp (hU hb)).2.symm,(same a ha b hb).2⟩
  have h : 0 < ((Event.width k-1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt (width_big k)
  rw [sum_const,nsmul_eq_mul,show V.card = Event.width k-1 by
    simp [V,card_erase_of_mem],one_div,mul_inv_cancel₀ h.ne']

end Target.Owners

#print axioms Target.Owners.run_cap
#print axioms Target.Owners.off
#print axioms Target.Owners.unused
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
