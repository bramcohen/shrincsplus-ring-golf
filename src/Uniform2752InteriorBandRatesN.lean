import Uniform2752InteriorBandRatesRuntime
import Uniform2752InteriorBandTripleN
import Uniform2752InteriorBandSixN

/-! Shared table construction in the forward pass. See InteriorTransportPrimitive2752.md. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

def pushN (I : Inputs) (T : Tables) (v : Cache.Donors) (t : Nat) : Tables :=
  (T.1 ++ [Cache.tripleN I v (10+t)],T.2 ++ [Cache.sixN I v t])

def advanceN (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) (A : Forward) (t : Nat) : Forward :=
  let p := perFT K P I D (padded I A t) A.state.sel t
  let v := if t ≤ 35 then A.state.sel ++ [zmax (p.map (·.1))] else A.state.sel
  let charges := A.state.charges ++ [p.map (·.2)]
  let T := if t ≤ 35 then pushN I A.tables v t else A.tables
  ⟨⟨v,charges⟩,T⟩

def forwardN (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) :=
  (List.range 44).foldl (advanceN K P I D) emptyForward

def ratesN (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (D : Descriptor) :=
  let A := forwardN K P I D
  finishFT K I A.tables A.state.sel A.state.charges

theorem pushN_eq (I : Inputs) (T : Tables) (v : Cache.Donors) (t : Nat) :
    pushN I T v t = pushTables I T v t := by
  rw [pushN,Cache.tripleN_eq,Cache.sixN_eq]
  rfl

theorem advanceN_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) : advanceN K P I D = advance K P I D := by
  funext A t
  simp only [advanceN,pushN_eq,advance]

theorem ratesN_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) : ratesN K P I D = ratesF K P I D := by
  simp only [ratesN,forwardN,advanceN_eq,ratesF,forward]

#print axioms ratesN_eq
end Uniform2752InteriorBandRates
