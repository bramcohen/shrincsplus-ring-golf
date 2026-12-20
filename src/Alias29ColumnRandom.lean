import Alias29ColumnOpponent
import ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase
/- Independent tables and private coins, adapted from S2795.RedProjGen and RedProjGame.
Regenerate via alias29_column_projection.py. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

theorem evalSPMF_bind_congr_support {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x ∈ support mx, 𝒮[f x] = 𝒮[g x]) :
    𝒮[mx >>= f] = 𝒮[mx >>= g] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply tsum_congr; intro x
  by_cases hx : x ∈ support mx
  · congr 1
    rw [← probOutput_evalSPMF, h x hx, probOutput_evalSPMF]
  · have hz : Pr[= x | mx] = 0 := probOutput_eq_zero mx x hx
    rw [hz, zero_mul, zero_mul]

def sampleFnD {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : α → ProbComp β) : ProbComp (α → β) :=
  match L with
  | [] => pure (fun _ => dflt)
  | a :: rest => do
      let v ← m a
      let f ← sampleFnD rest dflt m
      return Function.update f a v

theorem sampleFnD_erase {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (dflt : β)
    (m : α → ProbComp β) (a : α) (ha : a ∈ L) :
    𝒮[sampleFnD L dflt m] =
      𝒮[m a >>= fun v => sampleFnD (L.erase a) dflt m >>= fun f => pure (Function.update f a v)] := by
  induction L with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨_, hndRest⟩
    by_cases hax : a = x
    · subst hax; simp [sampleFnD, List.erase_cons_head]
    · have haRest : a ∈ rest := by
        rcases List.mem_cons.mp ha with rfl | hr
        · exact absurd rfl hax
        · exact hr
      have herase : (x :: rest).erase a = x :: rest.erase a := List.erase_cons_tail (by simp [Ne.symm hax])
      rw [herase]
      simp only [sampleFnD, bind_assoc, pure_bind]
      trans 𝒮[m x >>= fun vx => m a >>= fun va => sampleFnD (rest.erase a) dflt m >>= fun f =>
          pure (Function.update (Function.update f a va) x vx)]
      · apply evalSPMF_bind_congr' _; intro vx
        simpa only [bind_assoc, pure_bind] using
          R97ProbBase.evalSPMF_bind_left (ih hndRest haRest) (fun f => pure (Function.update f x vx))
      · rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _; intro va
        apply evalSPMF_bind_congr' _; intro vx
        apply evalSPMF_bind_congr' _; intro f
        rw [Function.update_comm hax]

theorem sampleFnD_absorb {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (dflt : β) (m : α → ProbComp β) (a : α) (ha : a ∈ L)
    (k : (α → β) → ProbComp γ) :
    𝒮[m a >>= fun v => sampleFnD L dflt m >>= fun f => k (Function.update f a v)] =
      𝒮[sampleFnD L dflt m >>= k] := by
  rw [R97ProbBase.evalSPMF_bind_left (sampleFnD_erase L hnd dflt m a ha) k]
  simp only [bind_assoc, pure_bind]
  trans 𝒮[m a >>= fun v => m a >>= fun v0 => sampleFnD (L.erase a) dflt m >>= fun f =>
      k (Function.update (Function.update f a v0) a v)]
  · apply evalSPMF_bind_congr' _; intro v
    simpa only [bind_assoc, pure_bind] using
      R97ProbBase.evalSPMF_bind_left (sampleFnD_erase L hnd dflt m a ha) (fun f => k (Function.update f a v))
  · apply evalSPMF_bind_congr' _; intro v
    have hupd : ∀ (v0 : β) (f : α → β), Function.update (Function.update f a v0) a v = Function.update f a v :=
      fun v0 f => Function.update_idem (f := f) (a := a) v0 v
    simp_rw [hupd]
    exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero (m a) (by simp) _

/-! ### 2. `shared_eager` for any absorbing hash sampler -/

theorem mem_support_sampleFnD {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : α → ProbComp β) {f : α → β}
    (hf : f ∈ support (sampleFnD L dflt m)) : ∀ x ∈ L, f x ∈ support (m x) := by
  induction L generalizing f with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    simp only [sampleFnD, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    obtain ⟨v, hv, g, hg, rfl⟩ := hf
    intro x hx
    by_cases e : x = a
    · subst e; rwa [Function.update_self]
    · rw [Function.update_of_ne e]; exact ih hg x ((List.mem_cons.1 hx).resolve_left e)

/-- Every element of a finite type. -/
noncomputable def allOf (α : Type) [Finite α] : List α := (Fintype.ofFinite α).elems.toList
theorem allOf_nodup (α : Type) [Finite α] : (allOf α).Nodup := Finset.nodup_toList _
theorem mem_allOf {α : Type} [Finite α] (x : α) : x ∈ allOf α := Finset.mem_toList.2 ((Fintype.ofFinite α).complete x)

/-- A table with independent entries; entry `a` has the law `m a`. -/
noncomputable def tab {α β : Type} [Finite α] [DecidableEq α] [Inhabited β] (m : α → ProbComp β) : ProbComp (α → β) := sampleFnD (allOf α) default m

theorem tab_absorb {α β γ : Type} [Finite α] [DecidableEq α] [Inhabited β] (m : α → ProbComp β) (a : α) (k : (α → β) → ProbComp γ) :
    𝒮[m a >>= fun v => tab m >>= fun f => k (Function.update f a v)] = 𝒮[tab m >>= k] :=
  sampleFnD_absorb _ (allOf_nodup α) _ m a (mem_allOf a) k

theorem mem_support_tab {α β : Type} [Finite α] [DecidableEq α] [Inhabited β] {m : α → ProbComp β} {f : α → β} (h : f ∈ support (tab m)) (x : α) :
    f x ∈ support (m x) := mem_support_sampleFnD _ _ m h x (mem_allOf x)

/-! ### Laws on hash functions that absorb fresh answers -/

theorem swap2 {α β γ : Type} (A : ProbComp α) (B : ProbComp β) (f : α → β → ProbComp γ) :
    𝒮[A >>= fun a => B >>= fun b => f a b] = 𝒮[B >>= fun b => A >>= fun a => f a b] := evalSPMF_bind_bind_swap A B f

def HashAbsorbs (D : Finset Query) (SH : ProbComp Hash) : Prop :=
  ∀ q ∈ D, ∀ (γ : Type) (k : Hash → ProbComp γ),
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u => SH >>= fun h => k (Function.update h q u)] =
      𝒮[SH >>= k]

/-- **Two absorbing laws agree** for whoever reads the hash only on `D`. -/
theorem absorbs_unique {D : Finset Query} {S S' : ProbComp Hash} (hS : HashAbsorbs D S) (hS' : HashAbsorbs D S') {γ : Type} (k : Hash → ProbComp γ)
    (hk : ∀ h h' : Hash, (∀ q ∈ D, h q = h' q) → 𝒮[k h] = 𝒮[k h']) : 𝒮[S >>= k] = 𝒮[S' >>= k] := by
  classical
  suffices H : ∀ E : Finset Query, E ⊆ D → ∀ k : Hash → ProbComp γ, (∀ h h' : Hash, (∀ q ∈ E, h q = h' q) → 𝒮[k h] = 𝒮[k h']) → 𝒮[S >>= k] = 𝒮[S' >>= k] from
    H D subset_rfl k hk
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro _ k hk
    have e : ∀ T : ProbComp Hash, 𝒮[T >>= k] = 𝒮[k fun _ => 0] := fun T =>
      (evalSPMF_bind_congr' T fun h => hk h (fun _ => 0) fun q hq => absurd hq (Finset.notMem_empty q)).trans
        (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero T (by simp) _)
    rw [e, e]
  | insert q E _ ih =>
    intro hE k hk
    have hq := hE (Finset.mem_insert_self q E)
    rw [← hS q hq γ k, ← hS' q hq γ k]
    refine evalSPMF_bind_congr' _ fun u => ih (fun x hx => hE (Finset.mem_insert_of_mem hx)) _ fun h h' hh => hk _ _ fun x hx => ?_
    by_cases e : x = q
    · subst e; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact hh x ((Finset.mem_insert.1 hx).resolve_left e)

theorem extend_empty_update (D : Finset Query) (g : D → BitVec 256) (q : Query) (hq : q ∈ D) (v : BitVec 256) :
    Function.update (extend D ∅ g) q v = extend D ∅ (Function.update g ⟨q, hq⟩ v) := by
  funext r
  by_cases e : r = q
  · subst e; simp [extend, hq]
  · have : ∀ hr : r ∈ D, (⟨r, hr⟩ : D) ≠ ⟨q, hq⟩ := fun hr h => e (congrArg Subtype.val h)
    rw [Function.update_of_ne e]
    by_cases hr : r ∈ D
    · simp [extend, hr, Function.update_of_ne (this hr)]
    · simp [extend, hr]

/-- A random table on `D` absorbs fresh answers. -/
theorem absorbs_tableDraw (D : Finset Query) : HashAbsorbs D (tableDraw D >>= fun g => pure (extend D ∅ g)) := fun q hq γ k => by
  classical
  simp only [bind_assoc, pure_bind, extend_empty_update D _ q hq]
  unfold tableDraw
  let _ : SampleableType (D → BitVec 256) := tableSampler D
  exact _root_.Alias29.Contest.absorb (⟨q, hq⟩ : D) fun g => k (extend D ∅ g)

noncomputable def unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) (b : β) :
    ProbComp α := by
  classical
  exact if h : ∃ a, f a = b then
    haveI : Nonempty {a // f a = b} := ⟨⟨h.choose, h.choose_spec⟩⟩
    Subtype.val <$> @uniformSample {a // f a = b} (SampleableType.ofFintype {a // f a = b})
  else ($ᵗ α : ProbComp α)

theorem probOutput_unifFiber_self {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    (a : α) : Pr[= a | unifFiber f (f a)] = ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞)⁻¹ := by
  classical
  unfold unifFiber
  have h : ∃ a', f a' = f a := ⟨a, rfl⟩
  rw [dif_pos h]
  have : Nonempty {a' // f a' = f a} := ⟨⟨a, rfl⟩⟩
  have hinj := probOutput_map_injective
    (@uniformSample {a' // f a' = f a} (SampleableType.ofFintype {a' // f a' = f a}))
    (Subtype.val_injective) (⟨a, rfl⟩ : {a' // f a' = f a})
  refine hinj.trans ?_
  rw [@probOutput_uniformSample {a' // f a' = f a} (SampleableType.ofFintype {a' // f a' = f a})]
  congr 2; rw [Fintype.card_subtype]

theorem probOutput_unifFiber_ne {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    {a : α} {b : β} (hb : ∃ a', f a' = b) (hne : f a ≠ b) : Pr[= a | unifFiber f b] = 0 := by
  classical
  unfold unifFiber
  rw [dif_pos hb, probOutput_map_eq_tsum_ite]
  refine ENNReal.tsum_eq_zero.mpr fun x => ?_
  rw [if_neg]; rintro rfl; exact hne x.2

theorem mem_support_unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    {b : β} (hb : ∃ a', f a' = b) {a : α} (ha : a ∈ support (unifFiber f b)) : f a = b := by
  classical
  unfold unifFiber at ha
  rw [dif_pos hb, support_map] at ha
  obtain ⟨x, _, rfl⟩ := ha; exact x.2

theorem unif_fiber_split {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) :
    𝒮[($ᵗ α : ProbComp α)] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= unifFiber f] := by
  classical
  apply evalSPMF_ext; intro a
  rw [probOutput_bind_eq_tsum, tsum_eq_single (f a)]
  · rw [probOutput_unifFiber_self, probOutput_map, probEvent_uniformSample, probOutput_uniformSample]
    have hF : ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞) ≠ 0 := by
      have : 0 < (Finset.univ.filter fun a' => f a' = f a).card := Finset.card_pos.mpr ⟨a, by simp⟩
      exact_mod_cast this.ne'
    rw [div_eq_mul_inv, mul_comm ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hF (ENNReal.natCast_ne_top _), mul_one]
  · intro b hb
    by_cases hex : ∃ a', f a' = b
    · rw [probOutput_unifFiber_ne f hex (Ne.symm hb), mul_zero]
    · rw [probOutput_map_eq_tsum_ite]
      have : ∀ x : α, (if b = f x then Pr[= x | ($ᵗ α : ProbComp α)] else 0) = 0 := by
        intro x; rw [if_neg]; rintro rfl; exact hex ⟨x, rfl⟩
      simp only [this, tsum_zero, zero_mul]

theorem unif_fiber_split_bind {α β γ : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    (k : α → ProbComp γ) :
    𝒮[($ᵗ α : ProbComp α) >>= k] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= fun b => unifFiber f b >>= k] := by
  rw [R97ProbBase.evalSPMF_bind_left (unif_fiber_split f) k, bind_assoc]

open Classical in
theorem probEvent_unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) {b : β} (hb : ∃ a, f a = b) (E : α → Prop) :
    Pr[E | unifFiber f b] = ((Finset.univ.filter fun a => f a = b ∧ E a).card : ℝ≥0∞) / (Finset.univ.filter fun a => f a = b).card := by
  rw [probEvent_eq_tsum_ite, tsum_fintype, ← Finset.sum_filter,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter E) fun a => f a = b]
  rw [Finset.sum_congr rfl (g := fun _ => ((Finset.univ.filter fun a => f a = b).card : ℝ≥0∞)⁻¹) fun a ha => ?_,
    Finset.sum_eq_zero (s := (Finset.univ.filter E).filter fun a => ¬ f a = b) fun a ha => probOutput_unifFiber_ne f hb (Finset.mem_filter.1 ha).2,
    add_zero, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, Finset.filter_filter]
  · congr 3; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  · obtain rfl := (Finset.mem_filter.1 ha).2; exact probOutput_unifFiber_self f a

attribute [irreducible] unifFiber

noncomputable def cb {α : Type} : OracleComp FSpec α → ℕ :=
  OracleComp.construct (fun _ => 0) fun q _ next =>
    match q, next with
    | .inl (.inl n), next => max (n + 1) (1 + Finset.univ.sup fun x : Fin (n + 1) => next x)
    | .inl (.inr _), next => Finset.univ.sup fun x : BitVec 256 => next x
    | .inr _, next => Finset.univ.sup fun x : Option (Bytes candidate.sizes.signature) => next x

theorem cb_coin {α : Type} (n : ℕ) (k : FSpec.Range (.inl (.inl n)) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inl (.inl n))) : OracleComp FSpec _) >>= k) =
      max (n + 1) (1 + Finset.univ.sup fun x : Fin (n + 1) => cb (k x)) := by simp [cb]
theorem cb_hash {α : Type} (q : Query) (k : FSpec.Range (.inl (.inr q)) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inl (.inr q))) : OracleComp FSpec _) >>= k) = Finset.univ.sup fun x : BitVec 256 => cb (k x) := by simp [cb]
theorem cb_sign {α : Type} (m : Message) (k : FSpec.Range (.inr m) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inr m)) : OracleComp FSpec _) >>= k) =
      Finset.univ.sup fun x : Option (Bytes candidate.sizes.signature) => cb (k x) := by simp [cb]

def tapeList (K : ℕ) : List (ℕ × ℕ) := (List.range K) ×ˢ (List.range K)
noncomputable def coinLaw (k : ℕ × ℕ) : ProbComp ℕ := (fun x : Fin (k.2 + 1) => x.val) <$> (query (spec := unifSpec) k.2 : ProbComp (Fin (k.2 + 1)))
/-- Coins for `K` steps. -/
noncomputable def TS (K : ℕ) : ProbComp Coins := sampleFnD (tapeList K) 0 coinLaw

theorem TS_absorb {K i n : ℕ} (hi : i < K) (hn : n < K) {γ : Type} (k : Coins → ProbComp γ) :
    𝒮[coinLaw (i, n) >>= fun v => TS K >>= fun tp => k (Function.update tp (i, n) v)] = 𝒮[TS K >>= k] :=
  sampleFnD_absorb (tapeList K) (List.nodup_range.product List.nodup_range) 0 coinLaw (i, n) (by unfold tapeList; simp [List.mem_product, hi, hn]) k

theorem coin_update (tp : Coins) (i n : ℕ) (x : Fin (n + 1)) : coin (Function.update tp (i, n) x.val) i n = x := by
  apply Fin.ext; simp [coin, Nat.mod_eq_of_lt x.isLt]


#print axioms tab_absorb
#print axioms unif_fiber_split
#print axioms TS_absorb
end Short2755.Primary.RootGame.Alias29.External.Projection
