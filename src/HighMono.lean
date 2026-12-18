import HighPayload
namespace Short2755.Primary.RootGame.HighTail.Bands
open Windows Grid.Join.CoverageSplit RateAudit FitsCert ShrincsGolfCandidate.CodeW Finset
open RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {U r d x j : ℕ} {S T : Set Choice}

theorem sendMore (sub : S ⊆ T) (h : sent U S r d x j) : sent U T r d x j := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨a,sub ha,p⟩

theorem knowMore (sub : S ⊆ T) (h : Known U S r d x) : Known U T r d x := by
  induction h with
  | seen h =>
    obtain ⟨a,ha,p⟩ := h
    exact .seen ⟨a,sub ha,p⟩
  | lower h _ ih => exact .lower h ih
  | merge h g _ ih =>
    exact .merge h g fun b hb bad => ih b hb fun e => bad (sendMore sub e)

theorem passMore {t : Choice} (sub : S ⊆ T) (h : passes U S t) : passes U T t := by
  refine ⟨fun i hi m hm => (h.1 i hi m hm).imp (sendMore sub) (knowMore sub), ?_⟩
  intro i hi
  obtain ⟨a,ha,p⟩ := h.2 i hi
  exact ⟨a,sub ha,p⟩

theorem hitMore (k : Fin 3) (n : ℕ) (A B : List Choice) (sub : A ⊆ B)
    (len : A.length ≤ B.length) : hits (excess k) n A ≤ hits (excess k) n B := by
  induction n generalizing A B with
  | zero =>
    rw [hits,hits]
    by_cases h : A.length ≤ 28
    · exact le_trans (by rw [excess,if_pos h]) (positive k B)
    have b : ¬ B.length ≤ 28 := by omega
    rw [excess,if_neg h,excess,if_neg b]
    apply umean_mono
    intro t
    split
    · rename_i h
      rw [if_pos (passMore (T:={a | a ∈ B}) (fun _ h' => sub h') h)]
    · split <;> norm_num
  | succ m ih =>
    rw [hits,hits]
    apply umean_mono
    intro a
    exact ih _ _ (List.cons_subset_cons a sub) (by simp [len])

theorem increase (k : Fin 3) : Monotone fun n => hits (excess k) n [] := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hits]
  exact (umean_const Choice _).symm.le.trans
    (umean_mono fun x => hitMore k n [] [x] (by simp) (by simp))

#print axioms increase
end
end Short2755.Primary.RootGame.HighTail.Bands
