import Uniform2754HighSourceOrderedEventOrdPinActivePart

/-! A common upper polynomial for a group of assignments.
The gates describe which visits can be hidden and which edges may
carry a mark. The gates are fixed before projecting to colors. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {α β : Type} [DecidableEq α] [DecidableEq β]
open ForestMass ForestJoint

structure Gates where
  hidden : Pin → Prop
  legal : ℕ → Site → Site → Prop

namespace Gates
variable (G : Gates) (R : ℕ → Finset Site) (E : Field)

def edge (v : Pin → PinFlow β) (t : ℕ) (x c : Site) (f : PinFlow β) : PinFlow β :=
  if c ∈ R (t+1) then 1 else
    1 + C (E t c) *
      ((if G.hidden (t+1,c) then activePart f else 0) +
       (if G.legal t x c then v (t+1,c) * f else 0))

def tree (v : Pin → PinFlow β) : ℕ → ℕ → Site → Site → PinFlow β
  | 0, _, _, _ => 1
  | m+1, t, x, c => G.edge R E v t x c
    (tree v m (t+1) c (step c false) * tree v m (t+1) c (step c true))

variable {R E} {v : Pin → PinFlow β} {m t : ℕ} {x c : Site}

theorem edge_nonneg (he : ∀ s y, 0 ≤ E s y) (hv : ∀ i, 0 ≤ v i)
    {f : PinFlow β} (hf : 0 ≤ f) : 0 ≤ G.edge R E v t x c f := by
  unfold edge
  split
  · exact zero_le_one
  refine add_nonneg zero_le_one (mul_nonneg (C_nonneg (he t c)) (add_nonneg ?_ ?_))
  · split
    · exact activePart_nonneg hf
    · exact le_rfl
  · split
    · exact mul_nonneg (hv _) hf
    · exact le_rfl

theorem tree_nonneg (he : ∀ s y, 0 ≤ E s y) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ G.tree R E v m t x c := by
  induction m generalizing t x c with
  | zero => rw [tree]; exact zero_le_one
  | succ m ih =>
    rw [tree]
    exact G.edge_nonneg he hv (mul_nonneg ih ih)

theorem edge_bound {P : Finset Pin} (he : ∀ s y, 0 ≤ E s y)
    (hh : ∀ i, i ∉ P → G.hidden i)
    (hl : ∀ s y z, canonLeg (R s) P s y z → G.legal s y z)
    {f g : PinFlow Pin} (hf : 0 ≤ f) (hfg : f ≤ g) :
    incoming R (fun _ => 0) P E t x c f ≤ G.edge R E X t x c g := by
  unfold incoming edge
  split
  · exact le_rfl
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (C_nonneg (he _ _)))
  · split
    · split
      · exact activePart_nonneg (hf.trans hfg)
      · exact le_rfl
    · rename_i hn
      rw [if_pos (hh _ hn)]
      refine le_trans ?_ (activePart_mono hfg)
      apply le_def.mpr
      intro U
      simp only [through,activePart]
      split_ifs
      all_goals first | exact le_rfl | exact coeff_nonneg hf _ | tauto
  · split
    · rename_i h
      rw [if_pos (hl _ _ _ h)]
      have e : marked (fun _ => 0) P (t+1) c = 1 := by simp [marked]
      rw [e,map_one,one_mul]
      exact mul_le_mul_of_nonneg_left hfg (X_nonneg _)
    · split
      · exact mul_nonneg (X_nonneg _) (hf.trans hfg)
      · exact le_rfl

theorem arc_bound {P : Finset Pin} (he : ∀ s y, 0 ≤ E s y)
    (hh : ∀ i, i ∉ P → G.hidden i)
    (hl : ∀ s y z, canonLeg (R s) P s y z → G.legal s y z) :
    arc R (fun _ => 0) P E m t x c ≤ G.tree R E X m t x c := by
  induction m generalizing t x c with
  | zero =>
    apply le_def.mpr
    intro U
    simp [arc,leg,tree,one_coeff,label]
  | succ m ih =>
    unfold arc
    rw [leg_succ,tree]
    have ha (z : Site) : 0 ≤ arc R (fun _ => 0) P E m (t+1) c z := by
      apply le_def.mpr
      intro A
      change 0 ≤ leg _ _ _ _ _ _ _ A
      unfold leg
      split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact mul_nonneg (he _ _) (label_nonneg (fun _ => le_rfl) he _ _ _ _)
    exact G.edge_bound he hh hl (mul_nonneg (ha _) (ha _))
      (mul_le_mul ih ih (ha _) (G.tree_nonneg he X_nonneg))

end Gates
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
