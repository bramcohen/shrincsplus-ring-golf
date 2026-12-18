import Uniform2754HighEndpointReturnCensus
import Uniform2754HighEndpointReturnWeights
import Uniform2754HighEndpointClassEightReturn
/-! (RD), counting side: the return part of class 8 at size m is at most
Σ_c Q · orderedCost(m - c) · coverCount c (m - c) / 1024^c, given the per-realization bound
`eachR` that charges each return tile its review alias weight (Population.upperAlias). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

theorem aliasNN (y : ℤ) : 0 ≤ LateCount.Full.aliasWeight y := by
  unfold LateCount.Full.aliasWeight; split_ifs <;> positivity

def retPred (R : Finset Cover.Tile) : Prop := ∀ τ ∈ R, τ.1 = 10 ∧ 0 ≤ τ.2 ∧ τ.2 ≤ 1024

section
variable {H : Type} [DecidableEq H] {xs : List (Cover.Mark H)} {f : FrameOf} {p : Tapes H} {t : ℕ}

theorem retPredOf (e : Cover.Complete f p t 11 xs) : retPred (retTiles xs) := by
  intro τ hτ
  have l := retLevel e hτ
  unfold retTiles at hτ
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
  have w := (Cover.Band.Trail.after _ e _ (List.mem_filter.mp hz).1).1.2
  change z.i = 10 at l
  have b := w.2.1
  rw [l] at b
  have s10 : size 10 = 1024 := by norm_num [size]
  exact ⟨l,w.1,by change z.x ≤ 1024; omega⟩

theorem retSub : retTiles xs ⊆ (xs.map Cover.forget).toFinset := by
  intro τ hτ
  unfold retTiles at hτ
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mp hz).1)
end

theorem prodAlias (R : Finset Cover.Tile) (h : retPred R) :
    ∏ τ ∈ R, LateCount.Full.aliasWeight τ.2 =
      (∏ τ ∈ R, (_root_.Uniform2754.EndCoverDP.Pack.tileWeight τ : ℚ)) / 1024^R.card := by
  rw [prod_congr rfl (g := fun τ => (_root_.Uniform2754.EndCoverDP.Pack.tileWeight τ : ℚ)/1024)
    (fun τ hτ => by
      obtain ⟨l,y0,y1⟩ := h τ hτ
      rw [LateCount.Full.aliasTile _ y0 y1]
      unfold _root_.Uniform2754.EndCoverDP.Pack.tileWeight
      rw [l]), prod_div_distrib, prod_const]

variable (k : Fin 3) {n i m : ℕ} (x : Ticket)

/-- Fixed template g and fixed return tiles R: the key assignments give orderedCost(m - |R|). -/
theorem fixedReturn (Q : ℚ) (nonneg : 0 ≤ Q) (A : Bucket n → Prop) (g : List Cover.Tile)
    (R : Finset Cover.Tile) (rate : Fin n → ℚ) (pos : ∀ a, 0 ≤ rate a)
    (eachR : ∀ b xs, A b → realization k x i 11 b xs → xs.map Cover.forget = g →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        Q * (∏ a ∈ owners xs, rate a) * ∏ τ ∈ retTiles xs, LateCount.Full.aliasWeight τ.2) :
    probability (fun b => A b ∧ ∃ xs, realization k x i 11 b xs ∧ xs.map Cover.forget = g ∧
        retTiles xs = R) ≤
      (Q * ∏ τ ∈ R, LateCount.Full.aliasWeight τ.2) * orderedCost univ rate (g.length - R.card) := by
  let B := fun (S : Finset (Fin n)) (σ : Equiv.Perm (Fin (g.length - R.card))) (b : Bucket n) =>
    A b ∧ ∃ xs, realization k x i 11 b xs ∧ xs.map Cover.forget = g ∧ retTiles xs = R ∧
      owners xs = S ∧ Cover.strip R xs = keys S σ ∧ Cover.follows R (keys S σ) xs
  have massNN : 0 ≤ Q * ∏ τ ∈ R, LateCount.Full.aliasWeight τ.2 :=
    mul_nonneg nonneg (prod_nonneg fun τ _ => aliasNN _)
  apply orderedUnion _ _ _ _ _ B
  · rintro b ⟨a,xs,e,hg,hR⟩
    have rc := retCard e
    have sc := stripCard e
    have len : xs.length = g.length := by rw [← hg, List.length_map]
    subst hR
    obtain ⟨σ,hσ⟩ := encodeKeys (m := g.length - (retTiles xs).card)
      (Cover.strip (retTiles xs) xs) (owners xs) (by omega) (fun a => stripMem e a) sc
    refine ⟨owners xs,mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,σ,a,xs,e,hg,rfl,rfl,
      hσ.symm,?_⟩
    rw [hσ]
    exact followsRet e
  intro S _ σ
  by_cases t : ∃ b, B S σ b
  · obtain ⟨b,a,xs,e,hg,hR,hS,hk,hf⟩ := t
    have bound := eachR b xs a e hg
    rw [hS,hR] at bound
    refine le_trans ?_ (le_of_le_of_eq bound (by ring))
    apply probMono
    rintro c ⟨d,ys,f,hg',_,_,hk',hf'⟩
    have same : ys = xs :=
      Cover.keysUnique R (keys S σ) (hg'.trans hg.symm) (hk'.trans hk.symm) hf' hf
    rw [same] at f
    exact ⟨d,fun _ hm => (Cover.Band.Trail.after _ f _ hm).1.2.2.2⟩
  have zero : probability (B S σ) = 0 := by
    simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg massNN (prod_nonneg fun a _ => pos a)

#print axioms fixedReturn

theorem ocNN (rate : Fin n → ℚ) (pos : ∀ a, 0 ≤ rate a) (j : ℕ) : 0 ≤ orderedCost univ rate j := by
  unfold orderedCost subsetCost
  exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => prod_nonneg (fun a _ => pos a)))

/-- **(RD)**: the return part of class 8 at size m, priced by the review's cover count with
`c` alias steps and `m - c` fresh labels and the factor 1/1024 per alias step. -/
theorem returnBound (Q : ℚ) (nonneg : 0 ≤ Q) (A : Bucket n → Prop) (rate : Fin n → ℚ)
    (pos : ∀ a, 0 ≤ rate a) (hm : m < 2048) (hm2 : 2 ≤ m)
    (eachR : ∀ b xs, A b → realization k x i 11 b xs → xs.length = m →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        Q * (∏ a ∈ owners xs, rate a) * ∏ τ ∈ retTiles xs, LateCount.Full.aliasWeight τ.2) :
    probability (bySizeR k x i 11 m A) ≤
      ∑ c ∈ Icc 1 2, Q * orderedCost univ rate (m - c) *
        ((_root_.Uniform2754.EndCoverDP.coverCount c (m - c) : ℚ) / 1024^c) := by
  let K := fun c => Q * orderedCost univ rate (m - c) / 1024^c
  have KNN (c : ℕ) : 0 ≤ K c := div_nonneg (mul_nonneg nonneg (ocNN rate pos _)) (by positivity)
  let E := fun (g : List Cover.Tile) (b : Bucket n) => A b ∧ ∃ xs, realization k x i 11 b xs ∧
    xs.map Cover.forget = g ∧ retTiles xs ≠ ∅
  let C := fun (g : List Cover.Tile) =>
    ∑ c ∈ Icc 1 2, K c * (_root_.Uniform2754.EndCoverDP.Pack.wt c g : ℚ)
  have step : probability (bySizeR k x i 11 m A) ≤ ∑ g ∈ templates 11 m, C g := by
    apply bucketUnion _ (templates 11 m) E C
    · rintro b ⟨a,xs,e,rfl,hr⟩
      refine ⟨xs.map Cover.forget,List.mem_toFinset.mpr (Cover.enumerated e le_rfl),a,xs,e,rfl,?_⟩
      intro h0
      apply hr
      have c1 := census e le_rfl
      have c2 := retCard e
      rw [h0,card_empty] at c2
      exact card_eq_zero.mp (by omega)
    intro g hg
    have hg' := List.mem_toFinset.mp hg
    have glen : g.length = m := _root_.Uniform2754.EndCoverDP.Pack.routes_length hg'
    have gnd : g.Nodup := Cover.routes_nodup hg'
    let J := (Icc 1 2).sigma (fun c => (g.toFinset.powersetCard c).filter retPred)
    refine le_trans (bucketUnion (E g) J
      (fun cR b => A b ∧ ∃ xs, realization k x i 11 b xs ∧ xs.map Cover.forget = g ∧
        retTiles xs = cR.2)
      (fun cR => (Q * ∏ τ ∈ cR.2, LateCount.Full.aliasWeight τ.2) *
        orderedCost univ rate (g.length - cR.2.card)) ?_ ?_) ?_
    · rintro b ⟨a,xs,e,hgx,hne⟩
      have rc := retCard e
      have len : xs.length = g.length := by rw [← hgx, List.length_map]
      have c1 := census e le_rfl
      have c3 := returnCount e le_rfl
      have cle : (retTiles xs).card ≤ 2 := by omega
      refine ⟨⟨(retTiles xs).card,retTiles xs⟩,mem_sigma.mpr ⟨mem_Icc.mpr
        ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr hne),cle⟩,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hgx ▸ retSub,rfl⟩,retPredOf e⟩⟩,a,xs,e,hgx,rfl⟩
    · intro cR _
      exact fixedReturn k x Q nonneg A g cR.2 rate pos
        (fun b xs a e hgx => eachR b xs a e (by rw [← glen, ← hgx, List.length_map]))
    rw [sum_sigma]
    apply sum_le_sum
    intro c hc
    calc ∑ R ∈ (g.toFinset.powersetCard c).filter retPred,
          (Q * ∏ τ ∈ R, LateCount.Full.aliasWeight τ.2) * orderedCost univ rate (g.length - R.card)
        = ∑ R ∈ (g.toFinset.powersetCard c).filter retPred,
            K c * ∏ τ ∈ R, (_root_.Uniform2754.EndCoverDP.Pack.tileWeight τ : ℚ) := by
          apply sum_congr rfl
          intro R hR
          have hR' := mem_filter.mp hR
          have cR := (mem_powersetCard.mp hR'.1).2
          rw [prodAlias R hR'.2, cR, glen]
          dsimp only [K]
          ring
      _ ≤ ∑ R ∈ g.toFinset.powersetCard c,
            K c * ∏ τ ∈ R, (_root_.Uniform2754.EndCoverDP.Pack.tileWeight τ : ℚ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => mul_nonneg (KNN c) (prod_nonneg fun _ _ => by positivity))
      _ = K c * (_root_.Uniform2754.EndCoverDP.Pack.wt c g : ℚ) := by
          rw [← mul_sum, LateCount.Full.wtPowerset g gnd c]
          push_cast
          rfl
  refine step.trans (le_of_le_of_eq ?_ rfl)
  dsimp only [C]
  rw [sum_comm]
  apply sum_le_sum
  intro c hc
  have hcm : c ≤ m := le_trans (mem_Icc.mp hc).2 hm2
  have t := _root_.Uniform2754.EndCoverDP.Pack.templatesAlias c m hcm hm
  have tq : (∑ g ∈ templates 11 m, (_root_.Uniform2754.EndCoverDP.Pack.wt c g : ℚ)) ≤
      (_root_.Uniform2754.EndCoverDP.coverCount c (m - c) : ℚ) := by exact_mod_cast t
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left tq (KNN c)) (le_of_eq ?_)
  dsimp only [K]
  ring

#print axioms returnBound
end
#print axioms aliasNN
#print axioms retPredOf
#print axioms retSub
#print axioms prodAlias
#print axioms ocNN
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
