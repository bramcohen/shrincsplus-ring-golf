import Uniform2752InteriorBandInputs
import Uniform2752InteriorBandLoadCert

/-! A checked band of any load gives `evalBand`. `Agrees L q`: the literal coverage
and tariffs of `L` are those of load `q`. Then `inputsL L k c = bandRateInputs k q c`
(`inputsL_eq`), and `evalA_eq`: evaluating the band with the prices of `ratesL`
is `evalBand k q c prev`. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Short2755.Primary.RootGame.Alias29.Contacts
open Uniform2752InteriorBandLoadCert (Load inputsL ratesL ratesL_eq)
noncomputable section
set_option autoImplicit false

theorem direct_eq (t : Bool) : Uniform2752InteriorBandLoadCert.direct t = Sieve.Large.Direct.Frame.allowances t := by
  cases t <;> rfl

structure Agrees (L : Load) (q : ℕ) : Prop where
  q_eq : L.q = q
  cover_eq : L.cover = Wave.coverage q Wave.cap28 (Wave.Books.uOf q) (Wave.Books.dOf q)
  tar_eq : L.tar = Uniform2752InteriorBandTariff.tariff Uniform2752InteriorBandTariffCheck.TK q

theorem inputsL_eq {L : Load} {q : ℕ} (h : Agrees L q) (k : Fin 3) (c : Case) :
    inputsL L k.val c = bandRateInputs k q c := by
  obtain ⟨t, e, j⟩ := c
  unfold inputsL bandRateInputs unitOf
  rw [h.q_eq, h.cover_eq, h.tar_eq]
  cases t <;> rfl

/-- The evaluation of a band with the prices of `ratesL`. -/
def evalA (L : Load) (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Option ℕ :=
  (matrixInputsWith k q c prev (ratesL L k.val c)).bind Inputs.roundedValue

theorem evalA_eq {L : Load} {q : ℕ} (hok : L.Ok) (hag : Agrees L q) (k : Fin 3) (c : Case) (prev : ℕ) :
    evalA L k q c prev = evalBand k q c prev := by
  unfold evalA evalBand matrixInputs
  rw [ratesL_eq hok, inputsL_eq hag]
  rfl

#print axioms evalA_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
