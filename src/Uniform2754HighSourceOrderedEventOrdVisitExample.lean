import Uniform2754HighSourceOrderedEventOrdVisitLeaf

/-! A positive one-date instance. At date 45 the outside parents of the two children of site zero are 1024 and 1025. The witness bound needs a single visit at each. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
theorem point_pos (s : Site) :
    0 < probability (fun y : Ticket => (Event.path 0 y).site 45 = s) := by
  let g (v : Site) := probability (fun y : Ticket => (Event.path 0 y).site 45 = v)
  have h : 1 ≤ ∑ v, g v := by
    rw [← prob_true (default : Ticket)]
    exact le_trans (probMono (fun y _ => ⟨(Event.path 0 y).site 45,mem_univ _,rfl⟩))
      (probUnion univ (fun v y => (Event.path 0 y).site 45 = v))
  have hu : ∑ v ∈ univ.erase s, g v ≤ (2048:ℚ) * rateWide 0 45 := by
    calc
      _ ≤ ∑ _v ∈ (univ : Finset Site).erase s, rateWide 0 45 := by
        apply sum_le_sum
        intro v _
        simpa [g] using aliasWide 0 (show 45 ≤ 46 by decide) {v}
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]; norm_num [Site]
  have hl : (2048:ℚ) * rateWide 0 45 < 1 := by decide +kernel
  rw [← add_sum_erase _ g (mem_univ s)] at h
  change 0 < g s
  linarith

theorem open_pos :
    0 < probability (fun b : Bucket 29 => OpenJ 0 b 1 45 0) := by
  let site (i : Fin 29) : Site := if i = 0 then 1024 else 1025
  let H (i : Fin 29) (y : Ticket) := (Event.path 0 y).site 45 = site i
  have hp : 0 < probability (history H) := by
    rw [historyProb]
    exact prod_pos fun i _ => point_pos _
  refine hp.trans_le (probMono ?_)
  intro b hb
  constructor
  · intro j
    have h : ∃ i, ∃ d, step ((Event.tapes 0 b).pos i 45) d = step 0 j := by
      cases j
      · exact ⟨0,true,by change step ((Event.path 0 (b 0)).site 45) true = _; rw [show (Event.path 0 (b 0)).site 45 = site 0 from hb 0]; unfold site; decide +kernel⟩
      · exact ⟨1,false,by change step ((Event.path 0 (b 1)).site 45) false = _; rw [show (Event.path 0 (b 1)).site 45 = site 1 from hb 1]; unfold site; decide +kernel⟩
    exact (closed_iff_parent _ _ _ |>.mpr h).symm
  · rintro ⟨i,hi⟩
    have hv : site i = 0 := (hb i).symm.trans hi
    unfold site at hv
    split at hv <;> revert hv <;> decide

#print axioms open_pos
theorem terminal :
    probability (fun b : Bucket 29 => OpenJ 0 b 1 45 0) ≤
      (29 * rateWide 0 45)^2 := by
  let H : Fin 29 → Ticket → Prop := fun _ _ => True
  let V : Bool → Site := fun b => if b then 1025 else 1024
  have h := witness_union H (fun b y => heldBy 0 y (.vis 45 (V b)))
    (fun _ => rateWide 0 45) (by
      intro i S
      apply leaf_of_unique (H i) _ (fun _ => 45) (rateWide 0) 45 (by decide +kernel) S (fun _ _ => rfl)
      · intro y a _ b _ ha hb
        have he : V a = V b := (show (Event.path 0 y).site 45 = V a from ha).symm.trans hb
        cases a <;> cases b <;> revert he <;> decide
      · exact fun v _ => fresh 0 45 (by decide) (V v))
  have hH : probability (history H) = 1 := by
    rw [historyProb]
    exact prod_eq_one fun i _ => prob_true (default : Ticket)
  rw [hH,one_mul,prod_const,card_univ,Fintype.card_bool] at h
  refine le_trans (probMono ?_) h
  intro b hb
  refine ⟨fun _ => trivial,?_⟩
  intro j
  have hh : ∀ x ∈ ({0} : Finset Site), ¬ Visited (Event.tapes 0 b) 45 x := by
    simpa using hb.2
  have hc := hb.1
  have hstep : step (V j) (!j) = step 0 j := by cases j <;> unfold V <;> decide +kernel
  have hne : V j ∉ ({0} : Finset Site) := by cases j <;> decide
  exact closed_outside _ _ _ hh (mem_singleton_self 0) rfl (hc j).symm hne hstep

#print axioms terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
