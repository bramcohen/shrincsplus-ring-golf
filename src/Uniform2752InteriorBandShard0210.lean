import Uniform2752InteriorBandInputs
import Uniform2752InteriorBandShardCert0210
import Uniform2752InteriorBandReuse

/-! Shard (0,21,0) by certificate (InteriorJointClosure2752 section 4.1, cached
form). `inputsL_eq`: the literal band inputs of ShardCert0210 are
`bandRateInputs 0 21`. `evalCert_eq`: given the certificate (`certB`), the
evaluation with the certified prices is `evalBand`. `evalCertT_eq`: the same
with the transport reuse tables `T` and merged tariffs (`certT`, `pricesT`).
`evalCertC_eq`: the same with literal charge rows `C` (`certTC`, `pricesC`);
`evalCertF_eq` from `certF`, the same check through the grouped descriptors. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Short2755.Primary.RootGame.Alias29.Contacts
open Uniform2752InteriorBandShardCert0210 (inputsL inputsM cover21 direct0 tar21 tar21_eq certB cert_of_certB certT certTC slotOK perT_M certF certF_eq)
noncomputable section
set_option autoImplicit false

theorem cover21_eq : cover21 = Wave.coverage 21 Wave.cap28 (Wave.Books.uOf 21) (Wave.Books.dOf 21) := by
  decide +kernel

theorem direct0_eq : direct0 = Sieve.Large.Direct.Frame.allowances false := rfl

theorem inputsL_eq (c : Case) (hc : c.1 = false) : inputsL c = bandRateInputs 0 21 c := by
  obtain ⟨t, e, j⟩ := c
  cases hc
  unfold inputsL bandRateInputs
  rw [tar21_eq, cover21_eq, direct0_eq]
  rfl

/-- The prices of a band from a certificate. -/
def pricesOf (c : Case) (sel : List (List ℕ)) : Uniform2752InteriorBandRates.Rates :=
  Uniform2752InteriorBandRates.finish Uniform2752InteriorBandShardCert0210.RK (inputsL c) sel
    ((List.range 44).map fun t => (Uniform2752InteriorBandRates.per Uniform2752InteriorBandShardCert0210.RK Uniform2752InteriorBandShardCert0210.PK (inputsL c) (sel.take t) t).map (·.2))

def evalCert (c : Case) (prev : ℕ) (sel : List (List ℕ)) : Option ℕ :=
  (matrixInputsWith 0 21 c prev (pricesOf c sel)).bind fun x => x.roundedValue

theorem evalCert_of_cert (c : Case) (hc : c.1 = false) (prev : ℕ) (sel : List (List ℕ))
    (h : Uniform2752InteriorBandRates.Cert Uniform2752InteriorBandShardCert0210.RK
      Uniform2752InteriorBandShardCert0210.PK (inputsL c) sel) :
    evalCert c prev sel = evalBand 0 21 c prev := by
  have e : pricesOf c sel = Uniform2752InteriorBandRates.rates Uniform2752InteriorBandShardCert0210.RK
      Uniform2752InteriorBandShardCert0210.PK (inputsL c) := (Uniform2752InteriorBandRates.rates_of_cert h).symm
  unfold evalCert evalBand matrixInputs
  rw [e, inputsL_eq c hc]
  rfl

theorem evalCert_eq (c : Case) (hc : c.1 = false) (prev : ℕ) (sel : List (List ℕ)) (h : certB c sel = true) :
    evalCert c prev sel = evalBand 0 21 c prev :=
  evalCert_of_cert c hc prev sel (cert_of_certB h)

theorem inputsL_tables (c : Case) :
    (inputsL c).tables false = Uniform2752InteriorBandTransportCheck.FN := by
  obtain ⟨t, e, j⟩ := c
  rfl

/-- `certT` gives the tables and the certificate. -/
theorem cert_of_certT {c : Case} {sel : List (List ℕ)} {T : Uniform2752InteriorBandRates.Tables}
    (h : certT c sel T = true) :
    Uniform2752InteriorBandRates.bandTables (inputsL c) sel = T ∧
      Uniform2752InteriorBandRates.Cert Uniform2752InteriorBandShardCert0210.RK Uniform2752InteriorBandShardCert0210.PK (inputsL c) sel := by
  unfold certT at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hT, hl⟩, hs⟩ := h
  refine ⟨hT, hl, fun t ht => ?_⟩
  rw [hs t ht, perT_M, ← hT, Uniform2752InteriorBandRates.perT_eq _ _ _ _ _ (inputsL_tables c)]

/-- The prices of a band from a certificate, with the reuse tables. -/
def pricesT (c : Case) (sel : List (List ℕ)) (T : Uniform2752InteriorBandRates.Tables) :
    Uniform2752InteriorBandRates.Rates :=
  Uniform2752InteriorBandRates.finishT Uniform2752InteriorBandShardCert0210.RK (inputsL c) T sel
    ((List.range 44).map fun t => (Uniform2752InteriorBandRates.perT Uniform2752InteriorBandShardCert0210.RK Uniform2752InteriorBandShardCert0210.PK (inputsM c) T sel t).map (·.2))

def evalCertT (c : Case) (prev : ℕ) (sel : List (List ℕ)) (T : Uniform2752InteriorBandRates.Tables) : Option ℕ :=
  (matrixInputsWith 0 21 c prev (pricesT c sel T)).bind fun x => x.roundedValue

theorem pricesT_eq (c : Case) (sel : List (List ℕ)) (T : Uniform2752InteriorBandRates.Tables)
    (hT : Uniform2752InteriorBandRates.bandTables (inputsL c) sel = T) : pricesT c sel T = pricesOf c sel := by
  unfold pricesT pricesOf
  have hc : ((List.range 44).map fun t => (Uniform2752InteriorBandRates.perT Uniform2752InteriorBandShardCert0210.RK
      Uniform2752InteriorBandShardCert0210.PK (inputsM c) T sel t).map (·.2)) =
      (List.range 44).map fun t => (Uniform2752InteriorBandRates.per Uniform2752InteriorBandShardCert0210.RK
        Uniform2752InteriorBandShardCert0210.PK (inputsL c) (sel.take t) t).map (·.2) := by
    apply List.map_congr_left
    intro t _
    rw [perT_M, ← hT, Uniform2752InteriorBandRates.perT_eq _ _ _ _ _ (inputsL_tables c)]
  rw [hc, ← hT, Uniform2752InteriorBandRates.finishT_eq _ _ _ _ (inputsL_tables c)]

theorem evalCertT_eq (c : Case) (hc : c.1 = false) (prev : ℕ) (sel : List (List ℕ)) (T : Uniform2752InteriorBandRates.Tables)
    (h : certT c sel T = true) : evalCertT c prev sel T = evalBand 0 21 c prev := by
  obtain ⟨hT, hc0⟩ := cert_of_certT h
  have e : evalCertT c prev sel T = evalCert c prev sel := by
    unfold evalCertT evalCert
    rw [pricesT_eq c sel T hT]
  rw [e, evalCert_of_cert c hc prev sel hc0]

/-- `certTC` gives the tables, the certificate and the charge rows. -/
theorem of_certTC {c : Case} {sel : List (List ℕ)} {T : Uniform2752InteriorBandRates.Tables}
    {C : List (List (ℕ × ℕ))} (h : certTC c sel T C = true) :
    Uniform2752InteriorBandRates.bandTables (inputsL c) sel = T ∧
      Uniform2752InteriorBandRates.Cert Uniform2752InteriorBandShardCert0210.RK Uniform2752InteriorBandShardCert0210.PK (inputsL c) sel ∧
      C = (List.range 44).map fun t => (Uniform2752InteriorBandRates.per Uniform2752InteriorBandShardCert0210.RK Uniform2752InteriorBandShardCert0210.PK (inputsL c) (sel.take t) t).map (·.2) := by
  unfold certTC at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hT, hl⟩, hC⟩, hs⟩ := h
  have slot (t : ℕ) (ht : t < 44) :
      (t < 36 → sel.getD t Uniform2752InteriorBandRates.zero10 = Uniform2752InteriorBandRates.zmax
        ((Uniform2752InteriorBandRates.per Uniform2752InteriorBandShardCert0210.RK Uniform2752InteriorBandShardCert0210.PK (inputsL c) (sel.take t) t).map (·.1))) ∧
      C.getD t [] = (Uniform2752InteriorBandRates.per Uniform2752InteriorBandShardCert0210.RK Uniform2752InteriorBandShardCert0210.PK (inputsL c) (sel.take t) t).map (·.2) := by
    have e := hs t ht
    unfold slotOK at e
    rw [perT_M, ← hT, Uniform2752InteriorBandRates.perT_eq _ _ _ _ _ (inputsL_tables c)] at e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    refine ⟨fun lt => ?_, e.2⟩
    have := e.1
    rw [if_pos lt] at this
    simpa using this
  refine ⟨hT, ⟨hl, fun t ht => (slot t (by omega)).1 ht⟩, ?_⟩
  apply List.ext_getElem
  · simp [hC]
  · intro n h1 h2
    have := (slot n (by omega)).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
    simp only [Option.getD_some] at this
    rw [this, List.getElem_map, List.getElem_range]

/-- The prices of a band from the combined certificate. -/
def pricesC (c : Case) (sel : List (List ℕ)) (T : Uniform2752InteriorBandRates.Tables)
    (C : List (List (ℕ × ℕ))) : Uniform2752InteriorBandRates.Rates :=
  Uniform2752InteriorBandRates.finishT Uniform2752InteriorBandShardCert0210.RK (inputsL c) T sel C

def evalCertC (c : Case) (prev : ℕ) (sel : List (List ℕ)) (T : Uniform2752InteriorBandRates.Tables)
    (C : List (List (ℕ × ℕ))) : Option ℕ :=
  (matrixInputsWith 0 21 c prev (pricesC c sel T C)).bind fun x => x.roundedValue

theorem evalCertC_eq (c : Case) (hc : c.1 = false) (prev : ℕ) (sel : List (List ℕ)) (T : Uniform2752InteriorBandRates.Tables)
    (C : List (List (ℕ × ℕ))) (h : certTC c sel T C = true) : evalCertC c prev sel T C = evalBand 0 21 c prev := by
  obtain ⟨hT, hc0, hC⟩ := of_certTC h
  have e : pricesC c sel T C = pricesOf c sel := by
    unfold pricesC pricesOf
    rw [← hT, Uniform2752InteriorBandRates.finishT_eq _ _ _ _ (inputsL_tables c), hC]
  have e2 : evalCertC c prev sel T C = evalCert c prev sel := by
    unfold evalCertC evalCert
    rw [e]
  rw [e2, evalCert_of_cert c hc prev sel hc0]

/-- `evalCertC_eq` from the check through the grouped descriptors. -/
theorem evalCertF_eq (c : Case) (hc : c.1 = false) (prev : ℕ) (sel : List (List ℕ))
    (T : Uniform2752InteriorBandRates.Tables) (C : List (List (ℕ × ℕ))) (h : certF c sel T C = true) :
    evalCertC c prev sel T C = evalBand 0 21 c prev :=
  evalCertC_eq c hc prev sel T C (by rw [← certF_eq]; exact h)

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
