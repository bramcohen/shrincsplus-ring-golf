import Uniform2754HighSourceOrderedEventOrdGasFamilies
import Uniform2754HighSourceOrderedEventOrdRunsOfSum

/-! The column supported by a single adjacent pair on day eleven. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.RunChain
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

theorem adjacent_runs (x : Site) : nxtRS {x,sh x} = some [2] := by
  have hcard : ({x,sh x} : Slice).card = 2 := card_pair (sh_ne_self x).symm
  have hn : ¬ IsFull {x,sh x} := by
    intro h
    have hu : ({x,sh x} : Slice) = univ := eq_univ_of_forall h
    rw [hu,card_univ,Fintype.card_fin] at hcard
    contradiction
  let l := runsOfZ (({x,sh x} : Slice).image cc)
  have hl : nxtRS {x,sh x} = some l := by
    refine (nxtRS_eq_some_iff_sites hn).mpr ⟨rfl,?_⟩
    intro c hc
    simp only [image_insert,image_singleton,mem_insert,mem_singleton,cc_sh] at hc ⊢
    rcases hc with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inl (add_sub_cancel_right _ _))
  obtain ⟨hr,ha⟩ := nxtRS_eq_some.mp hl
  have hs := (runsOf_sum hn hr).trans hcard
  have he : ∀ v : List ℕ, AllGe 2 v → v.sum = 2 → v = [2] := by
    rintro (_|⟨a,_|⟨b,w⟩⟩) hv hsum
    · simp at hsum
    · simp at hsum
      simp [hsum]
    · have h1 := hv a (by simp)
      have h2 := hv b (by simp)
      simp only [List.sum_cons] at hsum
      omega
  rw [hl,he l ha hs]

def sink (N : ℕ) (x : Site) : Family N := fun i => if i.val = 11 then {x,sh x} else ∅

theorem sink_mem {N n : ℕ} (hN : 11 ≤ N) (hn : 2 ≤ n) (roots : ℕ → Slice) (x : Site)
    (hx : x ∉ roots 11) (hy : sh x ∉ roots 11) :
    sink N x ∈ middle roots N n := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,
    ?_,?_⟩,?_⟩,?_⟩
  · intro h
    have he := congrFun h ⟨11,by omega⟩
    simp [sink] at he
  · simp [sink,ordNodes]
  · intro i y h
    by_cases hi : i.val = 11
    · simp only [sink,hi,↓reduceIte,mem_insert,mem_singleton] at h
      simp only [sink,hi,↓reduceIte,zero_add]
      rcases h with rfl|rfl
      · exact ⟨hx,Or.inl (by simp)⟩
      · exact ⟨hy,Or.inr ⟨x,by simp,rfl⟩⟩
    · simp [sink,hi] at h
  · intro i hi
    exact if_neg (by omega)
  · intro i hi
    exact if_neg (by omega)

theorem read_sink {N : ℕ} (hN : 11 ≤ N) (x : Site) (t : ℕ) :
    readDay (sink N x) t = if t = 11 then {x,sh x} else ∅ := by
  by_cases ht : t < N+1
  · simp [readDay,ht,sink]
  · simp [readDay,ht,show t ≠ 11 by omega]

theorem mass_sink (D : Schedule) {N : ℕ} (hN : 11 ≤ N) (x : Site) (n : ℕ) :
    D.mass (readDay (sink N x)) (n+2) 9 ∅ =
      D.w 11 * (siteAct 1 (D.B 11) (D.orph 11) (D.rootKid 11) ∅ x *
        siteAct 1 (D.B 11) (D.orph 11) (D.rootKid 11) ∅ (sh x)) := by
  have tail (m s : ℕ) (S : Slice) (hs : 11 ≤ s) :
      D.mass (readDay (sink N x)) m s S = 1 := by
    induction m generalizing s S with
    | zero => rfl
    | succ m ih =>
      rw [Schedule.mass,read_sink hN,if_neg (by omega),Schedule.edge_empty,ih _ _ (by omega),one_mul]
  rw [Schedule.mass,read_sink hN,if_neg (by decide),Schedule.edge_empty,one_mul,
    Schedule.mass,read_sink hN,if_pos rfl,tail _ _ _ (by decide),mul_one]
  simp [Schedule.edge,adjacent_runs,prod_pair (sh_ne_self x).symm]

#print axioms sink_mem
#print axioms mass_sink
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.RunChain
