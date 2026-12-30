import Uniform2752InteriorBandPerRuntime

/-! Compute selection vectors, both table prefixes and charges together.
See InteriorSlotState2752.md. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

structure Forward where
  state : State
  tables : Tables

def emptyForward : Forward := ⟨⟨[],[]⟩,([],[])⟩

def padded (I : Inputs) (A : Forward) (t : Nat) : Tables :=
  let all := bandTables I A.state.sel
  (A.tables.1 ++ all.1.drop t,A.tables.2 ++ all.2.drop t)

def pushTables (I : Inputs) (T : Tables) (v : Cache.Donors) (t : Nat) : Tables :=
  (T.1 ++ [Cache.triple I v (10+t)],T.2 ++ [Cache.six I v t])

def advance (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) (A : Forward) (t : Nat) : Forward :=
  let p := perFT K P I D (padded I A t) A.state.sel t
  let v := if t ≤ 35 then A.state.sel ++ [zmax (p.map (·.1))] else A.state.sel
  let charges := A.state.charges ++ [p.map (·.2)]
  let T := if t ≤ 35 then pushTables I A.tables v t else A.tables
  ⟨⟨v,charges⟩,T⟩

def forward (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) :=
  (List.range 44).foldl (advance K P I D) emptyForward

end Uniform2752InteriorBandRates
