import Uniform2752InteriorBandForwardState
import Uniform2752InteriorBandFinishF

/-! Direct forward evaluation without literal donor vectors or charge rows.
See InteriorSlotState2752.md. -/
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransportCheck Uniform2752InteriorBandTransportCheckG
open Uniform2752InteriorBandPrice (Tariff price)
set_option autoImplicit false

def ratesF (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (D : Descriptor) :=
  let A := forward K P I D
  finishFT K I A.tables A.state.sel A.state.charges

theorem ratesF_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) (hn : I.tables false = FN) (hg : I.tables true = FG)
    (hD : D = descOf I) : ratesF K P I D = rates K P I := by
  have tr := fold_tracks K P I D (fun v t => perF_eq K P I D v t hn hD) 44
  have hT : (forward K P I D).tables = bandTables I (forward K P I D).state.sel := tr.2.2
  have hS : (forward K P I D).state =
      (List.range 44).foldl (step K P I) ⟨[],[]⟩ := tr.1
  unfold ratesF
  dsimp only
  rw [hT,finishFT_eq _ _ _ _ _ hg,finishT_eq _ _ _ _ hn,hS]
  rfl

theorem rates_tariff_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (g : Nat → Tariff)
    (h : ∀ c y, price P (g c) y = price P (I.tariffOf c) y) :
    rates K P { I with tariffOf := g } = rates K P I := by
  have e : step K P { I with tariffOf := g } = step K P I := by
    funext S t
    have hs : site K { I with tariffOf := g } S.sel = site K I S.sel := rfl
    simp only [step,per,hs,h]
  unfold rates
  rw [e]
  rfl

theorem ratesF_tariff (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (g : Nat → Tariff) (D : Descriptor)
    (hn : I.tables false = FN) (hg : I.tables true = FG)
    (hD : D = descOf { I with tariffOf := g })
    (h : ∀ c y, price P (g c) y = price P (I.tariffOf c) y) :
    ratesF K P { I with tariffOf := g } D = rates K P I :=
  (ratesF_eq K P { I with tariffOf := g } D hn hg hD).trans (rates_tariff_eq K P I g h)

#print axioms ratesF_eq
#print axioms rates_tariff_eq
#print axioms ratesF_tariff
end Uniform2752InteriorBandRates
