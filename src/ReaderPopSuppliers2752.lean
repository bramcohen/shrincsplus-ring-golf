import ReaderPathPop2752
import ReaderPlaceFill2752

/-! Population suppliers for `hI_pop` and `hL_pop` (`ReaderPopulation2752.md`,
`ReaderLaunchWitness2752.md` §5).

* `placedExchange`, `placedExchange_table`: adaptive exchange on placed tables `Placed` paired with
  the `N`-step tape (`Fin N → BitVec 256`), transporting pre-exchange placed tables to destination
  placed tables `destFull S T.1 d` via `placeIndex` and `exchange_bijective`.
* `hL_pop_of_preExchange`: produces `hL_pop` on `Ω₀ × Fin (2^128) × Fin (2^128)` from a pre-exchange
  tape factor `equiv : E₀ × Tp N ≃ Ω₀`, with `L` false off usability and `tape_linked_sum` on usable
  pre-exchange slices (where the exchange is redone for each tape `d : Tp N`).
* `hI_pop_of_dest_fibers`: produces `hI_pop` on `Ω₀ × Fin (2^128) × Fin (2^128)` from a destination
  population equivalence `destEquiv : Z_dest ≃ Ω₀ × Fin (2^128) × Fin (2^128)` and per-place
  deleted-tuple splits `splitP : ∀ p, Base p × Vp p ≃ Z_dest` via `hI_of_vp_fibers`.
-/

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

/-! ### Placed adaptive exchange bijection (`Placed × tape ≃ Placed × tape`) -/

section placed_exchange
variable {m N : ℕ} (fams : Fin m → Family sz K) (Δ : Deep sz K) (bg : Query → BitVec 256)
  (sk : SecretKey) (gd : GateDisj fams Δ) (I : Query → BitVec 256)
  (hI : ∀ q, Gen sk q → placeT fams Δ bg sk I q = I q)

/-- Adaptive exchange as an equivalence on `Placed fams Δ bg sk I × (Fin N → BitVec 256)`. -/
def placedExchange (S : Adaptive (A := BitVec 256) (freeP fams Δ sk) N) :
    Placed fams Δ bg sk I × (Fin N → BitVec 256) ≃
      Placed fams Δ bg sk I × (Fin N → BitVec 256) :=
  ((placeIndex fams Δ bg sk gd I hI).prodCongr (Equiv.refl (Fin N → BitVec 256))).trans
    ((Equiv.ofBijective (Alias29.U2752.Coupled.exchange S)
        (Alias29.U2752.Coupled.exchange_bijective S)).trans
      ((placeIndex fams Δ bg sk gd I hI).symm.prodCongr (Equiv.refl (Fin N → BitVec 256))))

theorem placedExchange_table (S : Adaptive (A := BitVec 256) (freeP fams Δ sk) N)
    (T : Placed fams Δ bg sk I) (d : Fin N → BitVec 256) :
    ((placedExchange fams Δ bg sk gd I hI S (T, d)).1).1 = destFull S T.1 d := by
  change fillFree (placeT fams Δ bg sk I)
    (dest S (placeIndex fams Δ bg sk gd I hI T) d) = destFull S T.1 d
  rw [← exchange_fill S (placeT fams Δ bg sk I) (placeIndex fams Δ bg sk gd I hI T) d,
    ← placeIndex_read fams Δ bg sk gd I hI T]

end placed_exchange

/-! ### Pre-exchange tape-factor supplier for `hL_pop` -/

/-- Discharges `hL_pop` from a pre-exchange product `equiv : E₀ × Tp N ≃ Ω₀`, with `L` false off
usability and `tape_linked_sum` applied on each usable pre-exchange slice `(e, a, s)` as `d : Tp N`
varies (redoing the exchange for each tape). -/
theorem hL_pop_of_preExchange {Ω₀ E₀ : Type} [Fintype Ω₀] [Fintype E₀] {H N : ℕ}
    (Us : Ω₀ → Prop) (UsE : E₀ → Prop) (equiv : E₀ × Tp N ≃ Ω₀) (hN : N ≤ 2^127)
    (L : Ω₀ → Fin H → Fin H → Prop)
    (hUs : ∀ e d, Us (equiv (e, d)) → UsE e)
    (hL_off : ∀ ω a s, ¬ Us ω → ¬ L ω a s)
    (Nonterm : {e : E₀ // UsE e} → Fin H → Fin H → Fin N → Tp N → Prop)
    (PairEv : {e : E₀ // UsE e} → Fin H → Fin H → Fin N → Fin N → Tp N → Prop)
    (hcov : ∀ (e : {e : E₀ // UsE e}) a s d, L (equiv (e.1, d)) a s →
      (∃ i, Nonterm e a s i d) ∨ ∃ v u : Fin N, v < u ∧ PairEv e a s v u d)
    (hnt : ∀ (e : {e : E₀ // UsE e}) a s (i : Fin N),
      (∑ d : Tp N, ind (Nonterm e a s i d)) ≤
        Short2755.Windows.floorQ^2 * (Fintype.card (Tp N) : ℚ))
    (hpair : ∀ (e : {e : E₀ // UsE e}) a s (v u : Fin N), v < u →
      (∑ d : Tp N, ind (PairEv e a s v u d)) ≤
        Short2755.Windows.floorQ^2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp N) : ℚ)) :
    (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * ((H : ℚ) * H)) * (6 * (N : ℚ) * Short2755.Windows.floorQ^2) := by
  refine hL_of_tapes equiv L fun e a s => ?_
  by_cases he : UsE e
  · exact tape_linked_sum hN (fun d => L (equiv (e, d)) a s)
      (Nonterm ⟨e, he⟩ a s) (PairEv ⟨e, he⟩ a s)
      (hcov ⟨e, he⟩ a s) (hnt ⟨e, he⟩ a s) (hpair ⟨e, he⟩ a s)
  · have hz : (∑ d : Tp N, ind (L (equiv (e, d)) a s)) = 0 := by
      refine sum_eq_zero fun d _ => ?_
      have hnu : ¬ Us (equiv (e, d)) := fun hu => he (hUs e d hu)
      unfold ind
      rw [if_neg (hL_off (equiv (e, d)) a s hnu)]
    rw [hz]
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) (sq_nonneg _))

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

#print axioms placedExchange
#print axioms placedExchange_table
#print axioms hL_pop_of_preExchange
#print axioms hI_pop_of_dest_fibers
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
