import Uniform2752InteriorBandRatesN
import Uniform2752InteriorBandDirectSlots

/-! Forward evaluation with two-site early slots. See InteriorDirectSlots2752.md. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

def directPer (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) (T : Tables) (sel : List (List Nat)) (t : Nat) :=
  if t < I.j then
    (rowFlags (t/4)).map fun f =>
      earlyPair K (flagSite K I T sel (t+0) (t/4) f) (flagSite K I T sel (t+1) (t/4) f)
  else perFT K P I D T sel t

theorem directPer_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) (T : Tables) (sel : List (List Nat)) (t : Nat) :
    directPer K P I D T sel t = perFT K P I D T sel t := by
  unfold directPer
  split
  · rename_i h
    have ne : t ≠ I.j := by omega
    simp only [perFT,h,ne,if_true,if_false,show t+2-t=2 by omega,earlyPair_eq]
    rfl
  · rfl

def advanceD (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) (A : Forward) (t : Nat) : Forward :=
  let p := directPer K P I D (padded I A t) A.state.sel t
  let v := if t ≤ 35 then A.state.sel ++ [donors (p.map (·.1))] else A.state.sel
  let charges := A.state.charges ++ [p.map (·.2)]
  let T := if t ≤ 35 then pushN I A.tables v t else A.tables
  ⟨⟨v,charges⟩,T⟩

def forwardD (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) :=
  (List.range 44).foldl (advanceD K P I D) emptyForward

def ratesD (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (D : Descriptor) :=
  let A := forwardD K P I D
  finishFT K I A.tables A.state.sel A.state.charges

theorem ratesD_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) : ratesD K P I D = ratesF K P I D := by
  have e : advanceD K P I D = advanceN K P I D := by
    funext A t
    simp only [advanceD,advanceN,directPer_eq,donors_eq]
  rw [← ratesN_eq]
  simp only [ratesD,forwardD,ratesN,forwardN,e]

#print axioms ratesD_eq
end Uniform2752InteriorBandRates
