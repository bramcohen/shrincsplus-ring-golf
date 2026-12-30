import Uniform2752InteriorBandInputs
import Uniform2752InteriorBandShardCert0210

/-! Shard (0,21,0) by certificate (InteriorJointClosure2752 section 4.1, cached
form). `inputsL_eq`: the literal band inputs of ShardCert0210 are
`bandRateInputs 0 21`. `evalCert_eq`: given the certificate (`certB`), the
evaluation with the certified prices is `evalBand`. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Short2755.Primary.RootGame.Alias29.Contacts
open Uniform2752InteriorBandShardCert0210 (inputsL cover21 direct0 tar21 tar21_eq certB cert_of_certB)
noncomputable section
set_option autoImplicit false

theorem cover21_eq : cover21 = Wave.coverage 21 Wave.cap28 (Wave.Books.uOf 21) (Wave.Books.dOf 21) := by
  decide +kernel

theorem direct0_eq : direct0 = Sieve.Large.Direct.Frame.allowances false := rfl

theorem inputsL_eq (c : Case) : inputsL c = bandRateInputs 0 21 c := by
  obtain ⟨t, e, j⟩ := c
  unfold inputsL bandRateInputs
  rw [tar21_eq, cover21_eq, direct0_eq]
  rfl

/-- The prices of a band from a certificate. -/
def pricesOf (c : Case) (sel : List (List ℕ)) : Uniform2752InteriorBandRates.Rates :=
  Uniform2752InteriorBandRates.finish Uniform2752InteriorBandShardCert0210.RK (inputsL c) sel
    ((List.range 44).map fun t => (Uniform2752InteriorBandRates.per Uniform2752InteriorBandShardCert0210.RK Uniform2752InteriorBandShardCert0210.PK (inputsL c) (sel.take t) t).map (·.2))

def evalCert (c : Case) (prev : ℕ) (sel : List (List ℕ)) : Option ℕ :=
  (matrixInputsWith 0 21 c prev (pricesOf c sel)).bind fun x => x.roundedValue

theorem evalCert_eq (c : Case) (prev : ℕ) (sel : List (List ℕ)) (h : certB c sel = true) :
    evalCert c prev sel = evalBand 0 21 c prev := by
  unfold evalCert evalBand matrixInputs pricesOf
  rw [← Uniform2752InteriorBandRates.rates_of_cert (cert_of_certB h), inputsL_eq]
  rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
