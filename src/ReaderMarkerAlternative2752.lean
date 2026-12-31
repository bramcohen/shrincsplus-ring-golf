import ReaderPopSuppliers2752

/-! Alternative population suppliers via marker counts and destination fibres. -/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf Finset
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Channel
open _root_.Alias29.TableRun
open _root_.Alias29.Contest
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 550

variable {sz : Sizes} {K : Type}

def kcOf {P : Type} [Fintype P] (Pp : P → Prop) : ℚ :=
  ∑ p : P, ind (Pp p)

theorem kcOf_eq_card {P : Type} [Fintype P] (Pp : P → Prop) :
    kcOf Pp = (Fintype.card {p : P // Pp p} : ℚ) := by
  unfold kcOf ind
  rw [Fintype.card_subtype, card_filter]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : Pp p <;> simp [hp]

theorem kc_unusable_le {P : Type} [Fintype P] (Pp : P → Prop)
    (ord : {p : P // Pp p} → Fin (2^40) × Fin 26) (inj : Function.Injective ord) :
    119808 * kcOf Pp ≤ 3115008 * 2^40 := by
  rw [kcOf_eq_card]
  have hc : Fintype.card {p : P // Pp p} ≤ 2^40 * 26 := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective ord inj
  have hq : (Fintype.card {p : P // Pp p} : ℚ) ≤ (2^40 * 26 : ℕ) := by exact_mod_cast hc
  push_cast at hq
  linarith

theorem sub_count_eq_starCount (p : Service sz (K × Coord)) (t : Raw sz Bool)
    (x : K × Coord → Label) {Usable : Prop} (hu : Usable) (N : ℕ) :
    (Fintype.card {i : Fin N // Star p t x i.val} : ℚ) = starCount p t x Usable N := by
  unfold starCount ind
  rw [Fintype.card_subtype, card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases hs : Star p t x i.val <;> simp [hu, hs]

theorem sub_count_eq_middleCount (p : Service sz (K × Coord)) (t : Raw sz Bool)
    (x : K × Coord → Label) {V : Type} (md : MData V) (hid : History sz → V → Prop)
    {Usable : Prop} (hu : Usable) (N : ℕ) :
    (Fintype.card {i : Fin N // Mid p t x md hid i.val} : ℚ) =
      middleCount p t x md hid Usable N := by
  unfold middleCount ind
  rw [Fintype.card_subtype, card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases hm : Mid p t x md hid i.val <;> simp [hu, hm]

theorem kc_usable_le {P S : Type} [Fintype P] [Fintype S] [DecidableEq S] (Pp inSign : P → Prop)
    (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    {V : Type} (md : MData V) (hid : History sz → V → Prop) {Usable : Prop} (hu : Usable) (N : ℕ)
    (signOf : {q : P // Pp q ∧ inSign q} → S)
    (fib26 : ∀ s : S, (univ.filter (fun q => signOf q = s)).card ≤ 26)
    (padSlot : S × Fin 3115008 → {i : Fin N // Star p t x i.val})
    (padInj : Function.Injective padSlot)
    (midSlot : {q : P // Pp q ∧ ¬ inSign q} → {i : Fin N // Mid p t x md hid i.val})
    (midInj : Function.Injective midSlot) :
    119808 * kcOf Pp ≤ starCount p t x Usable N + 119808 * middleCount p t x md hid Usable N := by
  have hsplit : Fintype.card {q : P // Pp q} =
      Fintype.card {q : P // Pp q ∧ inSign q} + Fintype.card {q : P // Pp q ∧ ¬ inSign q} := by
    let eqv : {q : P // Pp q} ≃ {q : P // Pp q ∧ inSign q} ⊕ {q : P // Pp q ∧ ¬ inSign q} :=
      { toFun := fun ⟨q, hq⟩ => if hs : inSign q then .inl ⟨q, hq, hs⟩ else .inr ⟨q, hq, hs⟩
        invFun := fun | .inl ⟨q, hq, _⟩ => ⟨q, hq⟩ | .inr ⟨q, hq, _⟩ => ⟨q, hq⟩
        left_inv := fun ⟨q, hq⟩ => by by_cases hs : inSign q <;> simp [hs]
        right_inv := fun
          | .inl ⟨q, hq, hs⟩ => by simp [hs]
          | .inr ⟨q, hq, hs⟩ => by simp [hs] }
    rw [Fintype.card_congr eqv, Fintype.card_sum]
  have hs1 : Fintype.card {q : P // Pp q ∧ inSign q} ≤ 26 * Fintype.card S := by
    rw [← card_univ,
      card_eq_sum_card_fiberwise (f := signOf) (t := univ) (fun _ _ => mem_univ _)]
    calc (∑ s : S, (univ.filter (fun q => signOf q = s)).card)
        ≤ ∑ _s : S, 26 := sum_le_sum fun s _ => fib26 s
      _ = 26 * Fintype.card S := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have hs2 : Fintype.card S * 3115008 ≤ Fintype.card {i : Fin N // Star p t x i.val} := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective padSlot padInj
  have hm1 : Fintype.card {q : P // Pp q ∧ ¬ inSign q} ≤
      Fintype.card {i : Fin N // Mid p t x md hid i.val} :=
    Fintype.card_le_of_injective midSlot midInj
  rw [kcOf_eq_card, ← sub_count_eq_starCount p t x hu N, ← sub_count_eq_middleCount p t x md hid hu N,
    hsplit]
  have q1 : (Fintype.card {q : P // Pp q ∧ inSign q} : ℚ) ≤ 26 * (Fintype.card S : ℚ) := by
    exact_mod_cast hs1
  have q2 : (Fintype.card S : ℚ) * 3115008 ≤ (Fintype.card {i : Fin N // Star p t x i.val} : ℚ) := by
    exact_mod_cast hs2
  have q3 : (Fintype.card {q : P // Pp q ∧ ¬ inSign q} : ℚ) ≤
      (Fintype.card {i : Fin N // Mid p t x md hid i.val} : ℚ) := by
    exact_mod_cast hm1
  push_cast
  linarith

/-- Discharges `hKb` of `residual_blocks` and `installedPath2752_gates` on every exterior `ω`. -/
theorem hKb_of_markers {Ω₀ P : Type} [Fintype P] {H : ℕ} (Us : Ω₀ → Prop)
    (Pp : Ω₀ → Fin H → Fin H → P → Prop) (star M : Ω₀ → Fin H → Fin H → ℚ)
    (s0 : ∀ ω a s, 0 ≤ star ω a s) (m0 : ∀ ω a s, 0 ≤ M ω a s)
    (hun : ∀ ω, ¬ Us ω → ∀ a s, 119808 * kcOf (Pp ω a s) ≤ 3115008 * 2^40)
    (hus : ∀ ω, Us ω → ∀ a s, 119808 * kcOf (Pp ω a s) ≤ star ω a s + 119808 * M ω a s) :
    ∀ ω, 119808 * (∑ a, ∑ s, kcOf (Pp ω a s)) ≤ (∑ a, ∑ s, star ω a s) +
      119808 * (∑ a, ∑ s, M ω a s) + 3115008 * 2^40 * ((H : ℚ) * H) * ind (¬ Us ω) := by
  intro ω
  by_cases hu : Us ω
  · have hz : ind (¬ Us ω) = 0 := by unfold ind; rw [if_neg (not_not.mpr hu)]
    rw [hz, mul_zero, add_zero, mul_sum]
    calc (∑ a, 119808 * ∑ s, kcOf (Pp ω a s))
        = ∑ a, ∑ s, 119808 * kcOf (Pp ω a s) := sum_congr rfl fun a _ => mul_sum _ _ _
      _ ≤ ∑ a, ∑ s, (star ω a s + 119808 * M ω a s) :=
          sum_le_sum fun a _ => sum_le_sum fun s _ => hus ω hu a s
      _ = (∑ a, ∑ s, star ω a s) + 119808 * (∑ a, ∑ s, M ω a s) := by
          simp only [sum_add_distrib, ← mul_sum]
  · rw [ind_one hu, mul_one, mul_sum]
    have h1 : (∑ a : Fin H, 119808 * ∑ s : Fin H, kcOf (Pp ω a s)) ≤
        3115008 * 2^40 * ((H : ℚ) * H) := by
      calc (∑ a : Fin H, 119808 * ∑ s : Fin H, kcOf (Pp ω a s))
          = ∑ a : Fin H, ∑ s : Fin H, 119808 * kcOf (Pp ω a s) :=
            sum_congr rfl fun a _ => mul_sum _ _ _
        _ ≤ ∑ _a : Fin H, ∑ _s : Fin H, (3115008 * 2^40 : ℚ) :=
            sum_le_sum fun a _ => sum_le_sum fun s _ => hun ω hu a s
        _ = 3115008 * 2^40 * ((H : ℚ) * H) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hs : 0 ≤ ∑ a, ∑ s, star ω a s := sum_nonneg fun a _ => sum_nonneg fun s _ => s0 ω a s
    have hm : 0 ≤ ∑ a, ∑ s, M ω a s := sum_nonneg fun a _ => sum_nonneg fun s _ => m0 ω a s
    linarith

set_option exponentiation.threshold 1600 in
theorem hI_of_vp_fibers {Z P : Type} [Fintype Z] [Fintype P]
    (I : Z → Prop) (Bad : Z → Prop) (Pp Ip : Z → P → Prop)
    (Base Vp : P → Type) [∀ p, Fintype (Base p)] [∀ p, Fintype (Vp p)]
    (splitP : ∀ p, Base p × Vp p ≃ Z)
    (BaseGood : ∀ p, Base p → Prop)
    (hBad : (∑ z : Z, ind (Bad z)) ≤ (Fintype.card Z : ℚ) / 2^1500)
    (hCov : ∀ z, I z → Bad z ∨ ∃ p, BaseGood p ((splitP p).symm z).1 ∧ Ip z p)
    (hPp : ∀ p (b : Base p) (v : Vp p), BaseGood p b → Pp (splitP p (b, v)) p)
    (hRep : ∀ p (b : Base p), BaseGood p b →
      (∑ v : Vp p, ind (Ip (splitP p (b, v)) p)) ≤
        119808 * Short2755.Windows.floorQ * (Fintype.card (Vp p) : ℚ)) :
    (∑ z : Z, ind (I z)) ≤ (Fintype.card Z : ℚ) / 2^1500 +
      119808 * Short2755.Windows.floorQ * ∑ z : Z, kcOf (Pp z) := by
  have pw : ∀ z : Z, ind (I z) ≤
      ind (Bad z) + ∑ p : P, ind (BaseGood p ((splitP p).symm z).1 ∧ Ip z p) := by
    intro z
    have b0 := ind_nn (Bad z)
    have s0 : 0 ≤ ∑ p : P, ind (BaseGood p ((splitP p).symm z).1 ∧ Ip z p) :=
      sum_nonneg fun _ _ => ind_nn _
    by_cases hi : I z
    · rw [ind_one hi]
      rcases hCov z hi with hb | ⟨p, hg, hip⟩
      · rw [ind_one hb]; linarith
      · have hgi : BaseGood p ((splitP p).symm z).1 ∧ Ip z p := ⟨hg, hip⟩
        have h1 : (1 : ℚ) ≤ ∑ q : P, ind (BaseGood q ((splitP q).symm z).1 ∧ Ip z q) := by
          rw [← ind_one hgi]
          exact single_le_sum (fun _ _ => ind_nn _) (mem_univ p)
        linarith
    · unfold ind at *; rw [if_neg hi]; linarith
  have perP : ∀ p : P,
      (∑ z : Z, ind (BaseGood p ((splitP p).symm z).1 ∧ Ip z p)) ≤
        119808 * Short2755.Windows.floorQ * ∑ z : Z, ind (Pp z p) := by
    intro p
    rw [← (splitP p).sum_comp, ← (splitP p).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun b _ => ?_
    simp only [Equiv.symm_apply_apply]
    by_cases hg : BaseGood p b
    · have h1 : (∑ v : Vp p, ind (BaseGood p b ∧ Ip (splitP p (b, v)) p)) =
          ∑ v : Vp p, ind (Ip (splitP p (b, v)) p) := by
        refine sum_congr rfl fun v _ => ?_
        unfold ind
        by_cases hip : Ip (splitP p (b, v)) p <;> simp [hg, hip]
      have h2 : (∑ v : Vp p, ind (Pp (splitP p (b, v)) p)) = (Fintype.card (Vp p) : ℚ) := by
        calc (∑ v : Vp p, ind (Pp (splitP p (b, v)) p))
            = ∑ _v : Vp p, (1 : ℚ) := sum_congr rfl fun v _ => ind_one (hPp p b v hg)
          _ = (Fintype.card (Vp p) : ℚ) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [h1, h2]
      exact hRep p b hg
    · have h0 : (∑ v : Vp p, ind (BaseGood p b ∧ Ip (splitP p (b, v)) p)) = 0 := by
        refine sum_eq_zero fun v _ => ?_
        unfold ind; rw [if_neg (fun h => hg h.1)]
      rw [h0]
      exact mul_nonneg (by unfold Short2755.Windows.floorQ; positivity)
        (sum_nonneg fun _ _ => ind_nn _)
  calc (∑ z : Z, ind (I z))
      ≤ ∑ z : Z, (ind (Bad z) + ∑ p : P, ind (BaseGood p ((splitP p).symm z).1 ∧ Ip z p)) :=
        sum_le_sum fun z _ => pw z
    _ = (∑ z : Z, ind (Bad z)) +
          ∑ p : P, ∑ z : Z, ind (BaseGood p ((splitP p).symm z).1 ∧ Ip z p) := by
        rw [sum_add_distrib, sum_comm]
    _ ≤ (Fintype.card Z : ℚ) / 2^1500 +
          ∑ p : P, 119808 * Short2755.Windows.floorQ * ∑ z : Z, ind (Pp z p) :=
        add_le_add hBad (sum_le_sum fun p _ => perP p)
    _ = (Fintype.card Z : ℚ) / 2^1500 +
          119808 * Short2755.Windows.floorQ * ∑ z : Z, kcOf (Pp z) := by
        rw [← mul_sum, sum_comm]
        rfl

#print axioms kc_unusable_le
#print axioms kc_usable_le
#print axioms hKb_of_markers
#print axioms hI_of_vp_fibers
#print axioms kcOf_eq_card
#print axioms sub_count_eq_starCount
#print axioms sub_count_eq_middleCount
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest Cells exchange exchange_bijective fillFree
  exchange_fill)
open ShrincsGolf Finset
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Channel
open _root_.Alias29.TableRun
open _root_.Alias29.Contest
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 550

variable {sz : Sizes} {K : Type}

/-! ### Destination deleted-tuple fibre supplier for `hI_pop` -/

set_option exponentiation.threshold 1600 in
/-- Discharges `hI_pop` on `Ω₀ × Fin H × Fin H` from a destination population equivalence
`destEquiv : Z_dest ≃ Ω₀ × Fin H × Fin H` and per-place deleted-tuple splits
`splitP : ∀ p, Base p × Vp p ≃ Z_dest` via `hI_of_vp_fibers`. -/
theorem hI_pop_of_dest_fibers {Ω₀ Z_dest P_place : Type} [Fintype Ω₀] [Fintype Z_dest]
    [Fintype P_place] {H : ℕ}
    (destEquiv : Z_dest ≃ Ω₀ × Fin H × Fin H)
    (I : Ω₀ → Fin H → Fin H → Prop) (Kc : Ω₀ → Fin H → Fin H → ℚ)
    (I_dest Bad : Z_dest → Prop) (Pp_dest Ip_dest : Z_dest → P_place → Prop)
    (Base Vp : P_place → Type) [∀ p, Fintype (Base p)] [∀ p, Fintype (Vp p)]
    (splitP : ∀ p, Base p × Vp p ≃ Z_dest)
    (BaseGood : ∀ p, Base p → Prop)
    (hI_tr : ∀ z : Z_dest, I (destEquiv z).1 (destEquiv z).2.1 (destEquiv z).2.2 → I_dest z)
    (hKc_tr : ∀ z : Z_dest,
      kcOf (Pp_dest z) ≤ Kc (destEquiv z).1 (destEquiv z).2.1 (destEquiv z).2.2)
    (hBad : (∑ z : Z_dest, ind (Bad z)) ≤ (Fintype.card Z_dest : ℚ) / 2^1500)
    (hCov : ∀ z, I_dest z → Bad z ∨ ∃ p, BaseGood p ((splitP p).symm z).1 ∧ Ip_dest z p)
    (hPp : ∀ p (b : Base p) (v : Vp p), BaseGood p b → Pp_dest (splitP p (b, v)) p)
    (hRep : ∀ p (b : Base p), BaseGood p b →
      (∑ v : Vp p, ind (Ip_dest (splitP p (b, v)) p)) ≤
        119808 * Short2755.Windows.floorQ * (Fintype.card (Vp p) : ℚ)) :
    (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s := by
  have hfib := hI_of_vp_fibers I_dest Bad Pp_dest Ip_dest Base Vp splitP BaseGood hBad hCov hPp hRep
  have hcard : (Fintype.card Z_dest : ℚ) = (Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H) := by
    have c := Fintype.card_congr destEquiv
    simp only [Fintype.card_prod, Fintype.card_fin] at c
    exact_mod_cast c
  have hlhs : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤ ∑ z : Z_dest, ind (I_dest z) := by
    have e1 : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) =
        ∑ x : Ω₀ × Fin H × Fin H, ind (I x.1 x.2.1 x.2.2) := by
      simp only [Fintype.sum_prod_type]
    rw [e1, ← destEquiv.sum_comp]
    exact sum_le_sum fun z _ => ind_le_one_of _ _ (hI_tr z)
  have hrhs : (∑ z : Z_dest, kcOf (Pp_dest z)) ≤ ∑ ω, ∑ a, ∑ s, Kc ω a s := by
    have e2 : (∑ ω, ∑ a, ∑ s, Kc ω a s) =
        ∑ x : Ω₀ × Fin H × Fin H, Kc x.1 x.2.1 x.2.2 := by
      simp only [Fintype.sum_prod_type]
    rw [e2, ← destEquiv.sum_comp]
    exact sum_le_sum fun z _ => hKc_tr z
  have hmul : 119808 * Short2755.Windows.floorQ * (∑ z : Z_dest, kcOf (Pp_dest z)) ≤
      119808 * Short2755.Windows.floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s :=
    mul_le_mul_of_nonneg_left hrhs (by unfold Short2755.Windows.floorQ; positivity)
  rw [hcard] at hfib
  linarith

#print axioms hI_pop_of_dest_fibers
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
