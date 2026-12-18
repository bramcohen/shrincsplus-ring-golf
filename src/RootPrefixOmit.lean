import RootPrefixInv
namespace Short2755.Primary.RootGame.Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {G D : Type} [DecidableEq G]
    (P : Prm G D) (covered : List D → D → Prop)
    (mono : ∀ (a b : List D) (g : D), (∀ y ∈ a, y ∈ b) → covered a g → covered b g)

include mono in
theorem omitted (L N k : ℕ) (hk : k < N) :
    expectedValue (sampleList P.dist (L+N)) (fun t => ind (XkT covered L t k)) ≤
    expectedValue (sampleList P.dist (L+N)) (cov P covered) := by
  rw [←probEvent_eq_ev_ind, XkT_prob_eq P covered L N k hk,probEvent_eq_ev_ind]
  simp only [expectedValue_bind,expectedValue_pure]
  rw [ev_swap]
  have e : L+N = (L+N-1)+1 := by omega
  conv => rhs; rw [e,←ev_cat P (L+N-1) 1]
  apply expectedValue_mono
  intro b
  change cov P covered b ≤ _
  rw [←ev_const (sampleList P.dist 1) (cov P covered b)]
  apply expectedValue_mono
  intro d
  apply cov_mono P covered mono
  exact fun _ h => List.mem_append_left d h

include mono in
theorem prefixOmitted (q L N k : ℕ) (hk : k < N) :
    expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N)
      (fun e => ind (Xk covered (b.take q) e k))) ≤
    expectedValue (sampleList P.dist (min q L+N)) (cov P covered) := by
  rw [takeLaw P.dist L q (fun b => expectedValue (sampleList P.dist N)
    (fun e => ind (Xk covered b e k)))]
  refine le_trans (le_of_eq ?_) (omitted P covered mono (min q L) N k hk)
  rw [←ev_cat P (min q L) N]
  apply expectedValue_congr_of_support
  intro b hb
  apply expectedValue_congr_of_support
  intro e _
  rw [Xk_iff_XkT,sampleList_length_of_mem _ _ _ hb]
#print axioms prefixOmitted
end
end Short2755.Primary.RootGame.Counter92
