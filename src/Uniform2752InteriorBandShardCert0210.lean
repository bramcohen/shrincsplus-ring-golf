import Uniform2752InteriorBandRates
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandTransportCheck
import Uniform2752InteriorBandTransportCheckG
import Uniform2752InteriorBandSel0210
import Uniform2752InteriorBandTariffLit21c221
import Uniform2752InteriorBandTariffLit21c222
import Uniform2752InteriorBandTariffLit21c223
import Uniform2752InteriorBandTariffLit21c224
import Uniform2752InteriorBandTariffLit21c226
import Uniform2752InteriorBandTariffLit21c228
import Uniform2752InteriorBandTariffLit21c231
import Uniform2752InteriorBandTariffLit21c233
import Uniform2752InteriorBandTariffLit21c235

/-! The selection-vector certificates of shard (0,21,0), checked with the rates
imports only: literal coverage and allowances of load 21 (`cover21`, `direct0`,
proved equal to `Wave.coverage` and `allowances false` in Shard0210), one tariff
constant per coverage value (`tar21_eq`), `certB` and `cert_of_certB`. -/

namespace Uniform2752InteriorBandShardCert0210
set_option autoImplicit false

def RK : Uniform2752InteriorBandRates.Consts := {}
def PK := Uniform2752InteriorBandTariffCheck.PK

def cover21 : List Nat := [222, 222, 222, 222, 222, 222, 222, 222, 222, 222, 222, 222, 222, 222, 222, 222, 222, 222,
  223, 223, 223, 223, 223, 223, 222, 222, 221, 221, 222, 224, 226, 228, 231, 235, 235, 233]

def direct0 : List (Nat × Nat) :=
  List.replicate 10 (0,1) ++ [(13,1),(36,1),(12027367,584073),(3528926,194691),(1277971,83439),
    (2776063,194691),(7841077,584073),(905,73),(4992,511),(3328,511)]

def T221 := Uniform2752InteriorBandTariffLit21c221.L221
def T222 := Uniform2752InteriorBandTariffLit21c222.L222
def T223 := Uniform2752InteriorBandTariffLit21c223.L223
def T224 := Uniform2752InteriorBandTariffLit21c224.L224
def T226 := Uniform2752InteriorBandTariffLit21c226.L226
def T228 := Uniform2752InteriorBandTariffLit21c228.L228
def T231 := Uniform2752InteriorBandTariffLit21c231.L231
def T233 := Uniform2752InteriorBandTariffLit21c233.L233
def T235 := Uniform2752InteriorBandTariffLit21c235.L235

def tar21 : Nat → Uniform2752InteriorBandPrice.Tariff
  | 221 => T221
  | 222 => T222
  | 223 => T223
  | 224 => T224
  | 226 => T226
  | 228 => T228
  | 231 => T231
  | 233 => T233
  | 235 => T235
  | c => Uniform2752InteriorBandTariff.tariff Uniform2752InteriorBandTariffCheck.TK 21 c

theorem tar21_eq : tar21 = Uniform2752InteriorBandTariff.tariff Uniform2752InteriorBandTariffCheck.TK 21 := by
  funext c
  unfold tar21
  split
  · exact (Uniform2752InteriorBandTariffLit21c221.L221_eq).symm
  · exact (Uniform2752InteriorBandTariffLit21c222.L222_eq).symm
  · exact (Uniform2752InteriorBandTariffLit21c223.L223_eq).symm
  · exact (Uniform2752InteriorBandTariffLit21c224.L224_eq).symm
  · exact (Uniform2752InteriorBandTariffLit21c226.L226_eq).symm
  · exact (Uniform2752InteriorBandTariffLit21c228.L228_eq).symm
  · exact (Uniform2752InteriorBandTariffLit21c231.L231_eq).symm
  · exact (Uniform2752InteriorBandTariffLit21c233.L233_eq).symm
  · exact (Uniform2752InteriorBandTariffLit21c235.L235_eq).symm
  · rfl

/-- The band inputs of load 21 with literal coverage and allowances. -/
def inputsL (c : Bool × Nat × Nat) : Uniform2752InteriorBandRates.Inputs :=
  let (t,e,j) := c
  ⟨16, 21, e, j, t, direct0, cover21, tar21,
   fun guard => if guard then Uniform2752InteriorBandTransportCheckG.FG else Uniform2752InteriorBandTransportCheck.FN⟩

/-- Band `n` of the shard: its case, predecessor and certificate. -/
def bandAt (n : Nat) : (Bool × Nat × Nat) × Nat × List (List Nat) :=
  let x := Uniform2752InteriorBandSel0210.cases.getD n (0, 0, 0)
  ((false, x.1, x.2.1), x.2.2, Uniform2752InteriorBandSel0210.sels.getD n [])

/-- The certificate check of one band, slot by slot. -/
def certB (c : Bool × Nat × Nat) (sel : List (List Nat)) : Bool :=
  sel.length == 36 && (List.range 36).all fun t =>
    sel.getD t Uniform2752InteriorBandRates.zero10 ==
      Uniform2752InteriorBandRates.zmax ((Uniform2752InteriorBandRates.per RK PK (inputsL c) (sel.take t) t).map (·.1))

theorem cert_of_certB {c : Bool × Nat × Nat} {sel : List (List Nat)} (h : certB c sel = true) :
    Uniform2752InteriorBandRates.Cert RK PK (inputsL c) sel := by
  unfold certB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun t ht => h.2 t ht⟩

end Uniform2752InteriorBandShardCert0210
