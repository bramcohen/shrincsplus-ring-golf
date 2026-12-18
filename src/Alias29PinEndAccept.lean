import Alias29PinEndSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
variable {X H I : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
def labels (f : I ↪ H) (d : I → Pin) : H → Option Pin :=
  Function.extend f (fun i => some (d i)) (fun _ => none)
theorem acceptEnd (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    {x : H → X × Column} (sub : ∀ j, (x j).1 ∈ S j)
    {r : H → Run} (runs : ∀ j, Models8 (p (x j).1) w (r j))
    {h : H} {b : Column}
    (guard : GuardT (realize ((p (x h).1).site 44) (x h).2) (realize (w.site 44) b))
    {f : I ↪ H} {d : I → Pin}
    (stamps : ∀ i, r (f i)=.dark ∧ 36≤(d i).1 ∧
       extendedSite (p (x (f i)).1) (x (f i)).2 (d i).1=(d i).2 ∧ f i ≠ h) :
    (EndPlan.mk r (labels f d) h).fits g ∧ x ∈ (EndPlan.mk r (labels f d) h).box p w S b := by
  have blank : labels f d h=none :=
    Function.extend_apply' _ _ _ (by rintro ⟨i,e⟩;exact (stamps i).2.2.2 e)
  have hit (j) (e : Pin) (q : labels f d j=some e) : r j=.dark ∧ 36≤e.1 ∧
      extendedSite (p (x j).1) (x j).2 e.1=e.2 := by
    by_cases z : ∃ i, f i=j
    · obtain ⟨i,rfl⟩ := z
      rw [labels,f.injective.extend_apply] at q
      rw [←Option.some.inj q]
      exact ⟨(stamps i).1,(stamps i).2.1,(stamps i).2.2.1⟩
    rw [labels,Function.extend_apply' _ _ _ z] at q
    contradiction
  have fit (j) : ((r j).atSlot 0).central=(g j).live := by
    exact Bool.eq_iff_iff.mpr ((center8 (runs j)).symm.trans ((old j).1 _ (sub j)))
  refine ⟨⟨fun j => ⟨(runs j).1,fit j,fun e q => ⟨(hit j e q).1,(hit j e q).2.1⟩⟩,blank⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro j
  change x j ∈ if j=h then testBox p w (pool p w (S h) (r h)) b
    else bandBox p w (S j) (r j) (labels f d j)
  split
  · subst j
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨sub h,runs h⟩,mem_univ _⟩,guard⟩
  cases z : labels f d j with
  | none => exact mem_product.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,mem_univ _⟩
  | some e => exact mem_filter.mpr ⟨mem_product.mpr ⟨sub j,mem_univ _⟩,(hit j e z).2.2⟩
#print axioms acceptEnd
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
