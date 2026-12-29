import RetainCookPolicy2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Finset
open Reentry.Partial.Flex.Wide.History2754.Draws
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem suffix (J q slot : ℕ) (C : Finset Reentry.Partial.Flex.Wide.Ticket)
    (M : Finset Reentry.Partial.Flex.Wide.Ticket → Op) (V : ℕ → NOp)
    (x : WarmRaw2752.Mode) (fs : List WarmDemand2752.Level) (b : ℕ)
    (order : (fs.map WarmDemand2752.Level.v).Pairwise (· > ·))
    (members : ∀ v, v ∈ fs.map WarmDemand2752.Level.v ↔
      v ∈ heights J C ∧ 0 < v ∧ v < b)
    (policy : ∀ f ∈ fs, f.policy = WarmPolicy2752.policy q slot f.v)
    (pushes : ∀ f ∈ fs, V f.v = WarmRep2752.Inc x f) :
    Aligned (basket J C (PhysicalSum.ChainRim.rule q slot) M) V x (belowHeight J C b) fs := by
  induction fs generalizing b with
  | nil =>
    have eq : belowHeight J C b = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro v hv
      obtain ⟨a,c⟩ := mem_filter.mp hv
      by_contra! bad
      have := (members v).mpr ⟨a,bad,c⟩
      simp at this
    rw [eq]
    apply Aligned.nil
    · ext v
      simp [basket, live]
      omega
    · intro r _ _
      simp [basket, PhysicalSum.ChainRim.rule]
  | cons f fs ih =>
    rw [List.map_cons, List.pairwise_cons] at order
    simp only [List.map_cons, List.mem_cons] at members
    obtain ⟨hf,hp,hb⟩ := (members f.v).mp (Or.inl rfl)
    have high : ∀ v ∈ fs.map WarmDemand2752.Level.v, v < f.v := order.1
    have eq : belowHeight J C b = f.v := by
      apply le_antisymm
      · apply Finset.sup_le
        intro v hv
        obtain ⟨a,c⟩ := mem_filter.mp hv
        change v ≤ f.v
        by_cases z : 0 < v
        · rcases (members v).mpr ⟨a,z,c⟩ with e | h
          · exact e.le
          · exact (high v h).le
        omega
      · exact Finset.le_sup (f := id) (mem_filter.mpr ⟨hf,hb⟩)
    rw [eq]
    refine Aligned.cons hp ?bands ?distinct pushes ?step ?rest
    case step =>
      intro r _ hr
      exact rule_eq q slot r f hp (policy f (by simp)) hr
    case rest =>
      apply ih f.v order.2
      · intro v
        constructor
        · intro h
          obtain ⟨a,p,_⟩ := (members v).mp (Or.inr h)
          exact ⟨a,p,high v h⟩
        · rintro ⟨a,p,c⟩
          exact ((members v).mpr ⟨a,p,lt_trans c hb⟩).resolve_left c.ne
      · exact fun g hg => policy g (List.mem_cons_of_mem _ hg)
      · exact fun g hg => pushes g (List.mem_cons_of_mem _ hg)
    case bands =>
      ext v
      simp only [basket, live, mem_filter, List.mem_toFinset, List.map_cons, List.mem_cons]
      constructor
      · rintro ⟨a,p,c⟩
        exact (members v).mpr ⟨a,p,lt_of_le_of_lt c hb⟩
      · intro h
        obtain ⟨a,p,_⟩ := (members v).mp h
        exact ⟨a,p,h.elim (fun e => e.le) (fun hv => (high v hv).le)⟩
    case distinct =>
      rw [List.map_cons]
      exact (List.pairwise_cons.mpr order).imp (fun h => ne_of_gt h)

theorem aligned (J q slot : ℕ) (C : Finset Reentry.Partial.Flex.Wide.Ticket)
    (M : Finset Reentry.Partial.Flex.Wide.Ticket → Op) (V : ℕ → NOp)
    (x : WarmRaw2752.Mode) (fs : List WarmDemand2752.Level)
    (order : (fs.map WarmDemand2752.Level.v).Pairwise (· > ·))
    (members : ∀ v, v ∈ fs.map WarmDemand2752.Level.v ↔ v ∈ heights J C ∧ 0 < v)
    (policy : ∀ f ∈ fs, f.policy = WarmPolicy2752.policy q slot f.v)
    (pushes : ∀ f ∈ fs, V f.v = WarmRep2752.Inc x f) :
    Aligned (basket J C (PhysicalSum.ChainRim.rule q slot) M) V x (Reentry.Partial.Flex.Wide.History2754.Draws.ceiling J C) fs := by
  have high (v : ℕ) (h : v ∈ heights J C) : v < Reentry.Partial.Flex.Wide.History2754.Draws.ceiling J C + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) h)
  have eq : belowHeight J C (Reentry.Partial.Flex.Wide.History2754.Draws.ceiling J C + 1) = Reentry.Partial.Flex.Wide.History2754.Draws.ceiling J C := by
    unfold belowHeight
    rw [Finset.filter_true_of_mem high]
    rfl
  rw [← eq]
  apply suffix J q slot C M V x fs _ order _ policy pushes
  intro v
  rw [members]
  exact ⟨fun ⟨a,p⟩ => ⟨a,p,high v a⟩,fun ⟨a,p,_⟩ => ⟨a,p⟩⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
