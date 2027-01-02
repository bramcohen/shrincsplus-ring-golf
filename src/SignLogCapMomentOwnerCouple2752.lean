import SignLogCapMomentHTCouple2752
import Alias29Scan
import Uniform2754CallsFill

/-! # Owner Stage-Coupling Proof (`CERT.3.2.6.1`, Module 3)

Implements §2.3 of `docs/reduction/Carbon3StageCoupling.md`:
* **§1 (`owner_bal_rsd`, `owner_accept_mean`)**: instantiates the existential witnesses of
  `hstage0_of_coupling` (`N := Alias29.Shortage.Node`, `V := Alias29.Shortage.Ans`,
  `π := Alias29.Shortage.merkleNodeOf`, `res := Alias29.Shortage.rsd`,
  `acc := Draw.accept 0 c₀ Screened`) with 0 premises.
* **§2 (`ShpSite`, `OwnerSite`, `embedOrc`, `embedOwnerTape`, `fair_embedOwnerTape`,
  `embedOwnerTape_root_at`)**: deterministic bottom-up `Fair.fill` embedding of ordinal answer
  arrays `(OwnerSite w → Ans) × Tape Node Ans w → Tape Node Ans w` with exact uniform marginal
  (`Uniform2754.Calls.Fair`, `b = 1`).
* **§3 (`owner_cylinder_couple_le`, `owner_hcouple_concrete`)**: combines `expect_cyl_factor`,
  `expect_ordinal_coupled_le`, `fair_embedOwnerTape`, and the cold-fill domination inequality
  to discharge `hcouple` of `hstage0_of_coupling` verbatim (including empty-fiber safety).
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest Alias29.SearchCost
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd bal_rsd)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.CountScreen.Draw (accept layer)
open Uniform2753.CountScreen.Rates (hits)
open Uniform2754.Calls (Width Fair Tape needed shape limits)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
open Classical

/-! ## 1. Unconditional Owner witness balance and screened mean -/

theorem owner_bal_rsd : ∀ b ≤ 9, Bal fun v : Ans => rsd b (merkleNodeOf v) :=
  fun _ hb => bal_rsd (by omega)

theorem owner_screened_eq :
    hits * (data 0).screened = Uniform2754.Alt131.KH * Uniform2752.StrictGate.NSs := by
  decide

theorem owner_accept_mean {c₀ : ℕ} (hc₀ : c₀ < newCT 0) :
    (𝔼 v : Ans, if accept 0 c₀ (fun d => decide ((layer 0).Screened d)) v then (1 : ℝ) else 0) =
      ((Uniform2754.Alt131.KH * Uniform2752.StrictGate.NSs : ℕ) : ℝ) / Tt := by
  rw [screened_accept_mean (by decide : 0 < 4) hc₀, owner_screened_eq]

/-! ## 2. Bottom-up `Fair.fill` embedding `embedOwnerTape` (`b = 1`) -/

/-- All subtree caps of `s : Shp` fit inside `Fintype.card (Inp Node s)`. -/
def capsFit : Shp → Bool
  | .tip _ => true
  | .join _ n l r => decide (n ≤ 2 ^ 129) && capsFit l && capsFit r

theorem capsFit_shape (w : Width) : capsFit (shape w) = true := by
  cases w <;> decide

/-- Canonical fallback injection `Fin s.cap ↪ Inp Node s` when `capsFit s = true`. -/
def defaultInj : ∀ (s : Shp), capsFit s = true → (Fin s.cap ↪ Inp Node s)
  | .tip _, _ => Function.Embedding.refl _
  | .join _ n _ _, h =>
    have hn : n ≤ 2 ^ 129 := by
      simp only [capsFit, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1
    { toFun := fun k => (BitVec.ofNat 129 k.val, 0#129)
      inj' := fun a b hab => by
        have h1 : BitVec.ofNat 129 a.val = BitVec.ofNat 129 b.val := congrArg Prod.fst hab
        have h2 := congrArg BitVec.toNat h1
        simp only [BitVec.toNat_ofNat] at h2
        rw [Nat.mod_eq_of_lt (a.isLt.trans_le hn), Nat.mod_eq_of_lt (b.isLt.trans_le hn)] at h2
        exact Fin.ext h2 }

/-- Choose the exact discovered-list injection `k ↦ (lst s o)[k]` when `lst` is nodup and
full-length `s.cap`, otherwise fall back to `defaultInj`. -/
def chooseInj (s : Shp) (hfit : capsFit s = true) (o : Orc Node Ans s) :
    Fin s.cap ↪ Inp Node s :=
  if h : (lst merkleNodeOf rsd s o).Nodup ∧ (lst merkleNodeOf rsd s o).length = s.cap then
    { toFun := fun k => (lst merkleNodeOf rsd s o)[k.val]'(h.2.symm ▸ k.isLt)
      inj' := fun a b hab => by
        have hget := (List.Nodup.getElem_inj_iff h.1).mp hab
        exact Fin.ext hget }
  else
    defaultInj s hfit

theorem chooseInj_good (s : Shp) (hfit : capsFit s = true) (o : Orc Node Ans s)
    (hgood : Goodn merkleNodeOf rsd s o) (k : Fin s.cap) :
    chooseInj s hfit o k =
      (lst merkleNodeOf rsd s o)[k.val]'(hgood.len.symm ▸ k.isLt) := by
  have h : (lst merkleNodeOf rsd s o).Nodup ∧ (lst merkleNodeOf rsd s o).length = s.cap :=
    ⟨hgood.nodup, hgood.len⟩
  simp [chooseInj, h]

/-- Site-ordinal index type for all `Orc Node Ans s` functions below `s : Shp`. -/
def ShpSite : Shp → Type
  | .tip _ => Empty
  | .join _ _ l r => (ShpSite l ⊕ Fin l.cap) ⊕ (ShpSite r ⊕ Fin r.cap)

instance instFintypeShpSite : ∀ s : Shp, Fintype (ShpSite s)
  | .tip _ => inferInstanceAs (Fintype Empty)
  | .join _ _ l r => by
    haveI := instFintypeShpSite l
    haveI := instFintypeShpSite r
    exact inferInstanceAs (Fintype ((ShpSite l ⊕ Fin l.cap) ⊕ (ShpSite r ⊕ Fin r.cap)))

instance instDecidableEqShpSite : ∀ s : Shp, DecidableEq (ShpSite s)
  | .tip _ => inferInstanceAs (DecidableEq Empty)
  | .join _ _ l r => by
    haveI := instDecidableEqShpSite l
    haveI := instDecidableEqShpSite r
    exact inferInstanceAs (DecidableEq ((ShpSite l ⊕ Fin l.cap) ⊕ (ShpSite r ⊕ Fin r.cap)))

/-- Site-ordinal index type for the full Owner tape `Tape Node Ans w`. -/
abbrev OwnerSite (w : Width) : Type := ShpSite (shape w) ⊕ Fin (shape w).cap

/-- Bottom-up deterministic embedding `(ShpSite s → Ans) × Orc Node Ans s → Orc Node Ans s`. -/
def embedOrc : ∀ (s : Shp), capsFit s = true →
    (ShpSite s → Ans) × Orc Node Ans s → Orc Node Ans s
  | .tip _, _, _ => ()
  | .join _ _ l r, hfit, (ω, spare) =>
    have hL : capsFit l = true := by
      simp only [capsFit, Bool.and_eq_true] at hfit; exact hfit.1.2
    have hR : capsFit r = true := by
      simp only [capsFit, Bool.and_eq_true] at hfit; exact hfit.2
    let oL := embedOrc l hL (fun x => ω (.inl (.inl x)), spare.1.1)
    let fL := Fair.fill (chooseInj l hL oL) (fun k => ω (.inl (.inr k))) spare.1.2
    let oR := embedOrc r hR (fun x => ω (.inr (.inl x)), spare.2.1)
    let fR := Fair.fill (chooseInj r hR oR) (fun k => ω (.inr (.inr k))) spare.2.2
    ((oL, fL), (oR, fR))

/-- Bottom-up deterministic embedding `(OwnerSite w → Ans) × Tape Node Ans w → Tape Node Ans w`. -/
def embedOwnerTape (w : Width) :
    (OwnerSite w → Ans) × Tape Node Ans w → Tape Node Ans w := fun p =>
  let oRoot := embedOrc (shape w) (capsFit_shape w) (fun x => p.1 (.inl x), p.2.1)
  let fRoot := Fair.fill (chooseInj (shape w) (capsFit_shape w) oRoot)
    (fun k => p.1 (.inr k)) p.2.2
  (oRoot, fRoot)

/-- **Lemma 2.9(1) (`fair_embedOrc`)**: `embedOrc` has exact uniform marginal on `Orc Node Ans s`. -/
theorem fair_embedOrc : ∀ (s : Shp) (hfit : capsFit s = true),
    Fair (embedOrc s hfit)
  | .tip _, _ => by
    intro F
    have h1 : ∀ u : Unit, F u = F () := fun u => by cases u; rfl
    rw [Finset.expect_congr rfl fun u _ => h1 u, Fintype.expect_const, Fintype.expect_const]
  | .join _ _ l r, hfit => by
    have hL : capsFit l = true := by
      simp only [capsFit, Bool.and_eq_true] at hfit; exact hfit.1.2
    have hR : capsFit r = true := by
      simp only [capsFit, Bool.and_eq_true] at hfit; exact hfit.2
    have ihL := fair_embedOrc l hL
    have ihR := fair_embedOrc r hR
    -- Build Fair on each child pair `(o_child, f_child)` via `Fair.pair` + `Fair.extend`
    have hchild : ∀ (c : Shp) (hc : capsFit c = true), Fair (embedOrc c hc) →
        Fair (fun p : ((ShpSite c → Ans) × Orc Node Ans c) ×
            ((Fin c.cap → Ans) × (Inp Node c → Ans)) =>
          (embedOrc c hc p.1,
           Fair.fill (chooseInj c hc (embedOrc c hc p.1)) p.2.1 p.2.2)) := fun c hc ihc =>
      Fair.pair ihc (fun a => Fair.extend (chooseInj c hc (embedOrc c hc a)))
    have hboth := Fair.prod (hchild l hL ihL) (hchild r hR ihR)
    -- Reassociate `(ShpSite (.join _ _ l r) → Ans) × Orc Node Ans (.join _ _ l r)`
    let e : ((ShpSite (.join 0 0 l r) → Ans) ×
        ((Orc Node Ans l × (Inp Node l → Ans)) × (Orc Node Ans r × (Inp Node r → Ans)))) ≃
        (((ShpSite l → Ans) × Orc Node Ans l) × ((Fin l.cap → Ans) × (Inp Node l → Ans))) ×
        (((ShpSite r → Ans) × Orc Node Ans r) × ((Fin r.cap → Ans) × (Inp Node r → Ans))) :=
      { toFun := fun p =>
          (((fun x => p.1 (.inl (.inl x)), p.2.1.1),
            (fun k => p.1 (.inl (.inr k)), p.2.1.2)),
           ((fun x => p.1 (.inr (.inl x)), p.2.2.1),
            (fun k => p.1 (.inr (.inr k)), p.2.2.2)))
        invFun := fun q =>
          (Sum.elim (Sum.elim q.1.1.1 q.1.2.1) (Sum.elim q.2.1.1 q.2.2.1),
           ((q.1.1.2, q.1.2.2), (q.2.1.2, q.2.2.2)))
        left_inv := fun p => by
          rcases p with ⟨ω, ⟨⟨oL, fL⟩, ⟨oR, fR⟩⟩⟩
          apply Prod.ext
          · funext x
            rcases x with (x | k) | (x | k) <;> rfl
          · rfl
        right_inv := fun q => by
          rcases q with ⟨⟨⟨ωL, oL⟩, ⟨aL, fL⟩⟩, ⟨⟨ωR, oR⟩, ⟨aR, fR⟩⟩⟩
          rfl }
    have heFair : Fair e := fun F => ex_equiv e F
    exact heFair.comp hboth

/-- **Lemma 2.9(1) (`fair_embedOwnerTape`)**: `embedOwnerTape w` has exact uniform marginal
(`b = 1`) on `Tape Node Ans w`. -/
theorem fair_embedOwnerTape (w : Width) : Fair (embedOwnerTape w) := by
  have hbase := Fair.pair (fair_embedOrc (shape w) (capsFit_shape w))
    (fun a => Fair.extend (chooseInj (shape w) (capsFit_shape w)
      (embedOrc (shape w) (capsFit_shape w) a)))
  let e : ((OwnerSite w → Ans) × Tape Node Ans w) ≃
      ((ShpSite (shape w) → Ans) × Orc Node Ans (shape w)) ×
      ((Fin (shape w).cap → Ans) × (Inp Node (shape w) → Ans)) :=
    { toFun := fun p =>
        ((fun x => p.1 (.inl x), p.2.1), (fun k => p.1 (.inr k), p.2.2))
      invFun := fun q =>
        (Sum.elim q.1.1 q.2.1, (q.1.2, q.2.2))
      left_inv := fun p => by
        rcases p with ⟨ω, ⟨o, f⟩⟩
        apply Prod.ext
        · funext x
          rcases x with x | k <;> rfl
        · rfl
      right_inv := fun q => by
        rcases q with ⟨⟨ω1, o⟩, ⟨ω2, f⟩⟩
        rfl }
  have heFair : Fair e := fun F => ex_equiv e F
  exact heFair.comp hbase

/-- **Lemma 2.9(2) (root offer agreement)**: when the embedded `Orc` satisfies `Goodn`,
every discovered root input evaluates to the corresponding ordinal offer answer `ω (.inr k)`. -/
theorem embedOwnerTape_root_at (w : Width) (ω : OwnerSite w → Ans) (spare : Tape Node Ans w)
    (hgood : Goodn merkleNodeOf rsd (shape w) (embedOwnerTape w (ω, spare)).1)
    (k : Fin (shape w).cap) :
    (embedOwnerTape w (ω, spare)).2
      ((lst merkleNodeOf rsd (shape w) (embedOwnerTape w (ω, spare)).1)[k.val]'(hgood.len.symm ▸ k.isLt)) =
      ω (.inr k) := by
  have h1 := Fair.fill_at
    (chooseInj (shape w) (capsFit_shape w) (embedOwnerTape w (ω, spare)).1)
    (fun j => ω (.inr j)) spare.2 k
  rw [chooseInj_good (shape w) (capsFit_shape w) _ hgood k] at h1
  exact h1

/-! ## 3. Owner per-cylinder coupling and `owner_hcouple_concrete` (`CERT.3.2.6.1`) -/

/-- Per-cylinder Owner coupling bound via `expect_cyl_factor`, `expect_ordinal_coupled_le`,
`fair_embedOwnerTape`, and `owner_cold_fill_domination`. -/
theorem owner_cylinder_couple_le {D : Finset Query} (w : Width)
    (S_pre : Finset D) (v_pre : S_pre → Ans)
    (succ0 Good0 : (D → Ans) → Prop) (cost : (D → Ans) → ℕ)
    {c₀ : ℕ}
    (T_steps : ℕ)
    (stepReq : ℕ → List Ans → Option (Unread S_pre × OwnerSite w))
    (hdom : ∀ z₀ ω₀ (spare : Tape Node Ans w),
      let g := mergeCyl S_pre v_pre z₀
      let ω := (ordinalCouple stepReq T_steps (z₀, ω₀)).2
      let tp := embedOwnerTape w (ω, spare)
      let acc := accept 0 c₀ (fun d => decide ((layer 0).Screened d))
      succ0 g → Good0 g →
      Goodn merkleNodeOf rsd (shape w) tp.1 ∧
      cost g ≤ (ownerFixedBlocks w + 97) + needed merkleNodeOf rsd acc tp) :
    let R := blockRate BUDGET_SIGN
    let acc := accept 0 c₀ (fun d => decide ((layer 0).Screened d))
    (𝔼 g : D → Ans, if Cyl S_pre v_pre g ∧ succ0 g ∧ Good0 g then R ^ cost g else 0) ≤
    (R ^ (ownerFixedBlocks w + 97) *
      Weighted.offered merkleNodeOf rsd Uniform2754.Owner.ftsWeight acc
        R (shape w) (limits w).length) *
      (𝔼 g : D → Ans, if Cyl S_pre v_pre g then (1 : ℝ) else 0) := by
  let R := blockRate BUDGET_SIGN
  let acc := accept 0 c₀ (fun d => decide ((layer 0).Screened d))
  have hR1 : 1 ≤ R := blockRate_one _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hrew :
      (𝔼 g : D → Ans, if Cyl S_pre v_pre g ∧ succ0 g ∧ Good0 g then R ^ cost g else 0) =
      (𝔼 g : D → Ans,
        if Cyl S_pre v_pre g then (if succ0 g ∧ Good0 g then R ^ cost g else 0) else 0) :=
    Finset.expect_congr rfl fun g _ => by by_cases h1 : Cyl S_pre v_pre g <;> simp [h1]
  rw [hrew, expect_cyl_factor S_pre v_pre]
  refine mul_le_mul_of_nonneg_right ?_
    (Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num)
  let Gtp : Tape Node Ans w → ℝ := fun tp =>
    if Goodn merkleNodeOf rsd (shape w) tp.1 then R ^ needed merkleNodeOf rsd acc tp else 0
  let Ψ : (OwnerSite w → Ans) → ℝ := fun ω =>
    R ^ (ownerFixedBlocks w + 97) * (𝔼 spare : Tape Node Ans w, Gtp (embedOwnerTape w (ω, spare)))
  have hcouple :
      (𝔼 z : Unread S_pre → Ans,
        if succ0 (mergeCyl S_pre v_pre z) ∧ Good0 (mergeCyl S_pre v_pre z) then
          R ^ cost (mergeCyl S_pre v_pre z) else 0) ≤
      𝔼 ω : OwnerSite w → Ans, Ψ ω := by
    refine expect_ordinal_coupled_le stepReq T_steps _ Ψ fun z₀ ω₀ => ?_
    by_cases hsg : succ0 (mergeCyl S_pre v_pre z₀) ∧ Good0 (mergeCyl S_pre v_pre z₀)
    · rw [if_pos hsg]
      have hconst : R ^ cost (mergeCyl S_pre v_pre z₀) =
          𝔼 _spare : Tape Node Ans w, R ^ cost (mergeCyl S_pre v_pre z₀) :=
        (Fintype.expect_const _).symm
      rw [hconst]
      dsimp only [Ψ]
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun spare _ => ?_
      obtain ⟨hgood, hle⟩ := hdom z₀ ω₀ spare hsg.1 hsg.2
      dsimp only [Gtp]
      rw [if_pos hgood, ← pow_add]
      exact pow_le_pow_right₀ hR1 hle
    · rw [if_neg hsg]
      dsimp only [Ψ]
      refine mul_nonneg (pow_nonneg hR0 _) (Finset.expect_nonneg fun spare _ => ?_)
      dsimp only [Gtp]
      split_ifs
      · exact pow_nonneg hR0 _
      · exact le_rfl
  have hfair :
      (𝔼 ω : OwnerSite w → Ans, Ψ ω) =
      R ^ (ownerFixedBlocks w + 97) *
        Weighted.offered merkleNodeOf rsd Uniform2754.Owner.ftsWeight acc
          R (shape w) (limits w).length := by
    dsimp only [Ψ]
    rw [← Finset.mul_expect, ← ex_prod]
    congr 1
    exact fair_embedOwnerTape w Gtp
  exact hcouple.trans_eq hfair

/-- **Theorem 2.11 (`owner_hcouple_concrete`, `CERT.3.2.6.1`)**: discharges the full existential
`hcouple` premise of `hstage0_of_coupling` on any event `E` partitioned into disjoint post-setup
coordinate cylinders sharing a legal incoming carry `c₀ < newCT 0` (using `c₀ = 0` when `E` is
empty so the existential witness is unconditionally inhabited). -/
theorem owner_hcouple_concrete {D : Finset Query} {α : Type} [Fintype α] (w : Width)
    (E succ0 Good0 : (D → Ans) → Prop) (cost : (D → Ans) → ℕ)
    (S_pre : α → Finset D) (v_pre : ∀ a : α, S_pre a → Ans)
    (hpart : ∀ g, E g ↔ ∃ a, Cyl (S_pre a) (v_pre a) g)
    (hdisj : ∀ a b g, Cyl (S_pre a) (v_pre a) g → Cyl (S_pre b) (v_pre b) g → a = b)
    (c₀ : ℕ) (hc₀ : c₀ < newCT 0)
    (T_steps : α → ℕ)
    (stepReq : ∀ a : α, ℕ → List Ans → Option (Unread (S_pre a) × OwnerSite w))
    (hdom : ∀ a z₀ ω₀ (spare : Tape Node Ans w),
      let g := mergeCyl (S_pre a) (v_pre a) z₀
      let ω := (ordinalCouple (stepReq a) (T_steps a) (z₀, ω₀)).2
      let tp := embedOwnerTape w (ω, spare)
      let acc := accept 0 c₀ (fun d => decide ((layer 0).Screened d))
      succ0 g → Good0 g →
      Goodn merkleNodeOf rsd (shape w) tp.1 ∧
      cost g ≤ (ownerFixedBlocks w + 97) + needed merkleNodeOf rsd acc tp) :
    ∃ (N V : Type) (_ : Fintype N) (_ : DecidableEq N) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Nonempty V) (π : V → N) (res : ∀ b, N → Fin (2 ^ b)) (acc : V → Bool),
      (∀ b ≤ 9, Bal fun v => res b (π v)) ∧
      (𝔼 v, if acc v then (1 : ℝ) else 0) =
        ((Uniform2754.Alt131.KH * Uniform2752.StrictGate.NSs : ℕ) : ℝ) / Tt ∧
      (𝔼 g : D → Ans, if E g ∧ succ0 g ∧ Good0 g
        then blockRate BUDGET_SIGN ^ cost g else 0) ≤
      (blockRate BUDGET_SIGN ^ (ownerFixedBlocks w + 97) *
        Weighted.offered π res Uniform2754.Owner.ftsWeight acc
          (blockRate BUDGET_SIGN) (shape w) (limits w).length) *
        (𝔼 g : D → Ans, if E g then (1 : ℝ) else 0) := by
  refine ⟨Node, Ans, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨0#256⟩, merkleNodeOf, rsd,
    accept 0 c₀ (fun d => decide ((layer 0).Screened d)),
    owner_bal_rsd, owner_accept_mean hc₀, ?_⟩
  have hLpart : ∀ g, (E g ∧ succ0 g ∧ Good0 g) ↔ ∃ a, Cyl (S_pre a) (v_pre a) g ∧ succ0 g ∧ Good0 g :=
    fun g => by constructor
                · rintro ⟨hE, hs, hg⟩; obtain ⟨a, ha⟩ := (hpart g).mp hE; exact ⟨a, ha, hs, hg⟩
                · rintro ⟨a, ha, hs, hg⟩; exact ⟨(hpart g).mpr ⟨a, ha⟩, hs, hg⟩
  have hLdisj : ∀ a b g, (Cyl (S_pre a) (v_pre a) g ∧ succ0 g ∧ Good0 g) →
      (Cyl (S_pre b) (v_pre b) g ∧ succ0 g ∧ Good0 g) → a = b :=
    fun a b g ha hb => hdisj a b g ha.1 hb.1
  rw [expect_of_disjoint_cyl_partition (fun g => E g ∧ succ0 g ∧ Good0 g)
        (fun a g => Cyl (S_pre a) (v_pre a) g ∧ succ0 g ∧ Good0 g) hLpart hLdisj,
      expect_of_disjoint_cyl_partition E (fun a g => Cyl (S_pre a) (v_pre a) g) hpart hdisj,
      Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ =>
    owner_cylinder_couple_le w (S_pre a) (v_pre a) succ0 Good0 cost
      (T_steps a) (stepReq a) (hdom a)

#print axioms owner_bal_rsd
#print axioms owner_accept_mean
#print axioms fair_embedOrc
#print axioms fair_embedOwnerTape
#print axioms embedOwnerTape_root_at
#print axioms owner_cylinder_couple_le
#print axioms owner_hcouple_concrete

end
end Alias29.U2752.LogCap.Price
