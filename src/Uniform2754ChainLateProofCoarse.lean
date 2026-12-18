import Uniform2754ChainLateProofFirst
import Uniform2754HighSourceCollapse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable (k : Fin 3) (x : Ticket) (i : ℕ)

theorem priorTrack {n : ℕ} (a : Bucket n) (deep : prior k i x a)
    (l : Fin n) : ∃ m : Mode i, track k x i m (a l) := by
  by_cases same : Event.owner k (a l)=Event.owner k x
  · by_cases g : follows k x (a l) i
    · have matchDir : (Event.path k (a l)).dir i=(Event.path k x).dir i := by
        by_contra z
        have q : (Event.path k (a l)).dir i = !((Event.path k x).dir i) := by
          revert z
          cases (Event.path k (a l)).dir i <;> cases (Event.path k x).dir i <;> decide
        apply deep.2.1
        left
        refine ⟨l,?_⟩
        change (Event.path k (a l)).site (i+1)=Sibling (Event.path k x) i
        rw [Path.follows,g i le_rfl,q]
        rfl
      refine ⟨some none,?_,?_⟩
      · intro j hj
        rcases Nat.eq_or_lt_of_le hj with rfl|h
        · rw [Path.follows,Path.follows,g i le_rfl,matchDir]
        exact g j (by omega)
      apply lt_of_not_ge
      intro z
      apply deep.2.1
      right
      refine ⟨l,?_,z⟩
      change Sibling (Event.path k (a l)) i=Sibling (Event.path k x) i
      unfold Sibling
      rw [g i le_rfl,matchDir]
    unfold follows at g
    push Not at g
    obtain ⟨u,b,d⟩ := g
    exact departure k x (a l) i same u b d
  exact ⟨none,same⟩

theorem exposedTrack (hi : i<44) (m : Mode i) :
    Exposed k (time m) (track k x i m) := by
  intro a h n y b e
  refine trackKeep k x i m ?_ ?_ ?_ e
  · exact Fin.ext (congrArg (fun z : Fin 64 => z.val % Event.width k) (Wide.owner y a b))
  · unfold Event.digits
    rw [Wide.ranks]
  intro u v
  have t := timeBound i m
  exact Wide.start k y a b (by omega) (by omega)

variable {n : ℕ}

def coarse (hn : 0<n) (hi : i<44) (M : Fin n → Mode i) : Population k n i x := by
  let v := classification k x hn hi M
  let R := (v.U ∪ v.C)ᶜ
  have un (a : Fin n) (ha : a ∈ R) := mem_compl.mp ha
  refine ⟨fun a => track k x i (M a), R,v.U,v.C,?_,?_,?_,v.r,v.d,v.inner,
    fun a ha => v.valid a (un a ha),fun a ha => v.site a (un a ha),
    fun a ha => v.unique a (un a ha),fun a _ => exposedTrack k x i hi (M a),
    v.untouched,v.center,fun a _ => v.exposed a⟩
  · exact disjoint_left.mpr fun a u r => un a r (mem_union_left _ u)
  · refine disjoint_left.mpr fun a c q => ?_
    rcases mem_union.mp q with r|u
    · exact un a r (mem_union_right _ c)
    exact disjoint_left.mp v.separate c u
  intro a
  simp only [R,mem_union,mem_compl]
  tauto

theorem coarseCover (hn : 0<n) (hi : i<44) (b : Bucket n) (e : prior k i x b) :
    ∃ M ∈ (univ : Finset (Fin n → Mode i)), history (coarse k x i hn hi M).H b := by
  choose M hit using priorTrack k x i b e
  exact ⟨M,mem_univ _,hit⟩

theorem collapse (hn : 0<n) (hi : i<44) (d : ℕ) :
    (∑ M : Fin n → Mode i, (coarse k x i hn hi M).price d) ≤
      2 * (n.descFactorial d * singleMass k x i^(n-d) * singleMarked k x i^d) := by
  unfold singleMass singleMarked
  rw [←mixMoment n d (fun m => probability (track k x i m)) (singleFee k i),mul_sum]
  refine sum_le_sum fun M _ => ?_
  let v := coarse k x i hn hi M
  have le (a : Fin n) : v.unit a ≤ singleFee k i (M a) := by
    rw [←classFee k x hn hi M a]
    have h : 0 ≤ degreeScale k.val (i+1) := le_trans zero_le_one (le_max_left ..)
    change datedRate i v.U v.C v.r v.d a * _ ≤ baseRate i v.U v.C v.r v.d a * (degreeScale k.val (i+1)/2048)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold datedRate baseRate
    split_ifs <;> try exact le_rfl
    norm_cast
    exact min_le_left _ _
  have up : orderedCost univ v.unit d ≤ orderedCost univ (fun a => singleFee k i (M a)) d := by
    unfold orderedCost subsetCost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum fun t _ => prod_le_prod (fun a _ => v.rateNN a) (fun a _ => le a)
  rw [Population.price]
  refine (mul_le_mul_of_nonneg_left up (mul_nonneg (probNN _) (by norm_num))).trans_eq ?_
  rw [historyProb]
  change ((∏ a, probability (track k x i (M a))) * 2) * _ = _
  ring
#print axioms collapse
#print axioms coarseCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
