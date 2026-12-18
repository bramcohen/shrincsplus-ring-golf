import Uniform2754ChainHistoryTight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts Finset PhysicalRanks DeltaReturn
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {X : Type} {u : ℕ} {p : X → Path} {id : X → Fin u} {w : Path}
  {S T : Finset X} {M : ℚ} {g : Status}


-- A pricing proxy only. No substitution of physical histories or cohort advances.
def proxy : Status → Status
  | .released a i rad tag =>
      if 11-a ≤ 2 then .released 10 0 1 true else .released a i rad tag
  | g => g

theorem splitLaw (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S 11 M g) (og : ordinary g) :
    Bounds (w.site 44) (distribution p S M (w.site 44))
      (targetMass (kind 11 (proxy g))) (tightEdge (kind 11 (proxy g))/2048) := by
  have a := tightLaw hu hw old og
  cases g with
  | centered | pending => exact a
  | released b i rad tag =>
    simp only [proxy]
    split
    case isFalse => exact a
    rename_i ht
    have zz : targetMass (kind 11 (.released b i rad tag)) = 0 := by
      rw [←center_eq]; simp [Status.live]
    rw [zz] at a
    change Bounds _ _ 0 ((0:ℕ) / (2048:ℚ))
    refine ⟨a.pos,a.total,a.center,?_,by norm_num⟩
    intro r h
    obtain ⟨e,rfl⟩ := og
    have ne : r ≠ w.site 44+1 := by intro eq;subst r;exact (regionEnd _).2 h
    rw [distribution,if_neg ne,add_zero]
    by_cases z : M=0
    · rw [z,div_zero];positivity
    have nz := (Nat.cast_nonneg S.card).trans (totalHistory hu hw old)
    apply (div_le_iff₀ (lt_of_le_of_ne nz (Ne.symm z))).mpr
    rw [mul_comm]
    refine le_trans (physicalCap hu hw old e (filter_subset (fun x => (p x).site 44=r) S) r
      (nearby h) (fun _ hx => (mem_filter.mp hx).2)) ?_
    apply mul_le_mul_of_nonneg_left _ nz
    simp [edgeCap,ht]

section
variable {H : Type} [Fintype H] [DecidableEq H]
  {key : X → Fin u} {U : H → Finset X} {L : H → ℚ} {G : H → Status}

theorem splitTerminal [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, History p key w (U j) 11 (L j) (G j)) (og : ∀ j, ordinary (G j)) (sq : Bool) :
    (∑ a ∈ Fintype.piFinset U, momentAt (w.site 44) (sitesOf p a) (if sq then 2 else 1)) ≤
      (∏ j, L j)*tightPrice (proxy ∘ G) sq := by
  exact terminalFrom (t:=proxy ∘ G) hu hw old (fun j => splitLaw hu hw (old j) (og j)) sq

end
#print axioms splitTerminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
