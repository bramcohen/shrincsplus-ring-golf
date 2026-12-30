import Uniform2752InteriorBandRates
import Uniform2752InteriorBandTableEval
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
import Uniform2752InteriorBandTariffMerge21
import Uniform2752InteriorBandTariffGroup21
import Uniform2752InteriorBandPerF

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

/-- The reuse tables of band `n`. -/
def tabAt (n : Nat) : List (Nat × Nat × Nat) × List (List Nat) :=
  Uniform2752InteriorBandSel0210.tabs.getD n ([], [])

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

/-! The same tariffs with merged fee terms (Uniform2752InteriorBandFeeMerge): equal
prices, 93 fee terms in place of 1,224. -/

def mfees : Nat → List Uniform2752InteriorBandPrice.Fee
  | 221 => Uniform2752InteriorBandTariffMerge21.M221
  | 222 => Uniform2752InteriorBandTariffMerge21.M222
  | 223 => Uniform2752InteriorBandTariffMerge21.M223
  | 224 => Uniform2752InteriorBandTariffMerge21.M224
  | 226 => Uniform2752InteriorBandTariffMerge21.M226
  | 228 => Uniform2752InteriorBandTariffMerge21.M228
  | 231 => Uniform2752InteriorBandTariffMerge21.M231
  | 233 => Uniform2752InteriorBandTariffMerge21.M233
  | 235 => Uniform2752InteriorBandTariffMerge21.M235
  | c => Uniform2752InteriorBandFeeMerge.merge (tar21 c).fees

theorem mfees_eq (c : Nat) : Uniform2752InteriorBandFeeMerge.merge (tar21 c).fees = mfees c := by
  unfold mfees
  split
  · exact Uniform2752InteriorBandTariffMerge21.M221_eq
  · exact Uniform2752InteriorBandTariffMerge21.M222_eq
  · exact Uniform2752InteriorBandTariffMerge21.M223_eq
  · exact Uniform2752InteriorBandTariffMerge21.M224_eq
  · exact Uniform2752InteriorBandTariffMerge21.M226_eq
  · exact Uniform2752InteriorBandTariffMerge21.M228_eq
  · exact Uniform2752InteriorBandTariffMerge21.M231_eq
  · exact Uniform2752InteriorBandTariffMerge21.M233_eq
  · exact Uniform2752InteriorBandTariffMerge21.M235_eq
  · rfl

def tar21M (c : Nat) : Uniform2752InteriorBandPrice.Tariff := ⟨mfees c, (tar21 c).columns⟩

theorem tar21M_price (c : Nat) (y : List Nat) :
    Uniform2752InteriorBandPrice.price PK (tar21M c) y = Uniform2752InteriorBandPrice.price PK (tar21 c) y :=
  Uniform2752InteriorBandFeeMerge.price_lit PK (tar21 c) (mfees c) (mfees_eq c) y

/-- `inputsL` with the merged tariffs. -/
def inputsM (c : Bool × Nat × Nat) : Uniform2752InteriorBandRates.Inputs :=
  { inputsL c with tariffOf := tar21M }

theorem perT_tariff (K : Uniform2752InteriorBandRates.Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs) (g : Nat → Uniform2752InteriorBandPrice.Tariff)
    (hg : ∀ c y, Uniform2752InteriorBandPrice.price P (g c) y = Uniform2752InteriorBandPrice.price P (I.tariffOf c) y)
    (T : Uniform2752InteriorBandRates.Tables) (sel : List (List Nat)) (t : Nat) :
    Uniform2752InteriorBandRates.perT K P { I with tariffOf := g } T sel t =
      Uniform2752InteriorBandRates.perT K P I T sel t := by
  have hs : Uniform2752InteriorBandRates.siteT K { I with tariffOf := g } T sel =
      Uniform2752InteriorBandRates.siteT K I T sel := rfl
  unfold Uniform2752InteriorBandRates.perT
  simp only [hs, hg]

theorem perT_M (c : Bool × Nat × Nat) (T : Uniform2752InteriorBandRates.Tables) (sel : List (List Nat)) (t : Nat) :
    Uniform2752InteriorBandRates.perT RK PK (inputsM c) T sel t =
      Uniform2752InteriorBandRates.perT RK PK (inputsL c) T sel t := by
  have h : (inputsL c).tariffOf = tar21 := by obtain ⟨tr, e, j⟩ := c; rfl
  exact perT_tariff RK PK (inputsL c) tar21M (fun c' y => by rw [h]; exact tar21M_price c' y) T sel t

/-- The certificate check with the transport reuse tables `T` (InteriorTransportReuse2752) and the merged tariffs:
the tables are those of the band, and every slot holds its vector. -/
def certT (c : Bool × Nat × Nat) (sel : List (List Nat)) (T : Uniform2752InteriorBandRates.Tables) : Bool :=
  Uniform2752InteriorBandRates.bandTables (inputsL c) sel == T && sel.length == 36 && (List.range 36).all fun t =>
    sel.getD t Uniform2752InteriorBandRates.zero10 ==
      Uniform2752InteriorBandRates.zmax ((Uniform2752InteriorBandRates.perT RK PK (inputsM c) T sel t).map (·.1))

/-- The charge rows of band `n`. -/
def chgAt (n : Nat) : List (List (Nat × Nat)) := Uniform2752InteriorBandSel0210.chgs.getD n []

/-- One slot of the combined check: its vector (slots below 36) and its charge row,
from one evaluation of the slot. -/
def slotOK (c : Bool × Nat × Nat) (sel : List (List Nat)) (T : Uniform2752InteriorBandRates.Tables)
    (C : List (List (Nat × Nat))) (t : Nat) : Bool :=
  let r := Uniform2752InteriorBandRates.perT RK PK (inputsM c) T sel t
  (if t < 36 then sel.getD t Uniform2752InteriorBandRates.zero10 == Uniform2752InteriorBandRates.zmax (r.map (·.1))
    else true) && C.getD t [] == r.map (·.2)

/-- The combined check of a band: tables, 36 vectors and 44 charge rows. -/
def certTC (c : Bool × Nat × Nat) (sel : List (List Nat)) (T : Uniform2752InteriorBandRates.Tables)
    (C : List (List (Nat × Nat))) : Bool :=
  Uniform2752InteriorBandRates.bandTables (inputsL c) sel == T && sel.length == 36 && C.length == 44 &&
    (List.range 44).all (slotOK c sel T C)

/-! The grouped price descriptors (Uniform2752InteriorBandGrouped) of the merged
tariffs, as literals, and the combined check through `perFT`. -/

def D21 : Uniform2752InteriorBandRates.Descriptor
  | 221 => Uniform2752InteriorBandTariffGroup21.G221
  | 222 => Uniform2752InteriorBandTariffGroup21.G222
  | 223 => Uniform2752InteriorBandTariffGroup21.G223
  | 224 => Uniform2752InteriorBandTariffGroup21.G224
  | 226 => Uniform2752InteriorBandTariffGroup21.G226
  | 228 => Uniform2752InteriorBandTariffGroup21.G228
  | 231 => Uniform2752InteriorBandTariffGroup21.G231
  | 233 => Uniform2752InteriorBandTariffGroup21.G233
  | 235 => Uniform2752InteriorBandTariffGroup21.G235
  | c => Uniform2752InteriorBandPrice.group (tar21M c)

theorem D21_eq (c : Bool × Nat × Nat) : D21 = Uniform2752InteriorBandRates.descOf (inputsM c) :=
  Uniform2752InteriorBandRates.descOf_eq _ _ fun c' => by
    show Uniform2752InteriorBandPrice.group (tar21M c') = D21 c'
    unfold D21
    split
    · exact Uniform2752InteriorBandTariffGroup21.G221_eq
    · exact Uniform2752InteriorBandTariffGroup21.G222_eq
    · exact Uniform2752InteriorBandTariffGroup21.G223_eq
    · exact Uniform2752InteriorBandTariffGroup21.G224_eq
    · exact Uniform2752InteriorBandTariffGroup21.G226_eq
    · exact Uniform2752InteriorBandTariffGroup21.G228_eq
    · exact Uniform2752InteriorBandTariffGroup21.G231_eq
    · exact Uniform2752InteriorBandTariffGroup21.G233_eq
    · exact Uniform2752InteriorBandTariffGroup21.G235_eq
    · rfl

/-- `slotOK` through the grouped descriptors. -/
def slotF (c : Bool × Nat × Nat) (sel : List (List Nat)) (T : Uniform2752InteriorBandRates.Tables)
    (C : List (List (Nat × Nat))) (t : Nat) : Bool :=
  let r := Uniform2752InteriorBandRates.perFT RK PK (inputsM c) D21 T sel t
  (if t < 36 then sel.getD t Uniform2752InteriorBandRates.zero10 == Uniform2752InteriorBandRates.zmax (r.map (·.1))
    else true) && C.getD t [] == r.map (·.2)

theorem slotF_eq (c : Bool × Nat × Nat) (sel : List (List Nat)) (T : Uniform2752InteriorBandRates.Tables)
    (C : List (List (Nat × Nat))) (t : Nat) : slotF c sel T C t = slotOK c sel T C t := by
  unfold slotF slotOK
  rw [Uniform2752InteriorBandRates.perFT_eq _ _ _ _ _ _ _ (D21_eq c)]

def certF (c : Bool × Nat × Nat) (sel : List (List Nat)) (T : Uniform2752InteriorBandRates.Tables)
    (C : List (List (Nat × Nat))) : Bool :=
  Uniform2752InteriorBandRates.bandTables (inputsL c) sel == T && sel.length == 36 && C.length == 44 &&
    (List.range 44).all (slotF c sel T C)

theorem certF_eq (c : Bool × Nat × Nat) (sel : List (List Nat)) (T : Uniform2752InteriorBandRates.Tables)
    (C : List (List (Nat × Nat))) : certF c sel T C = certTC c sel T C := by
  unfold certF certTC
  have : slotF c sel T C = slotOK c sel T C := funext (slotF_eq c sel T C)
  rw [this]

/-- `slotF` with the reuse tables computed from the band (no table literal). -/
def slotP (c : Bool × Nat × Nat) (sel : List (List Nat)) (C : List (List (Nat × Nat))) (t : Nat) : Bool :=
  slotF c sel (Uniform2752InteriorBandRates.bandTables (inputsL c) sel) C t

/-- The combined check of a band with computed tables: 36 vectors and 44 charge rows. -/
def certP (c : Bool × Nat × Nat) (sel : List (List Nat)) (C : List (List (Nat × Nat))) : Bool :=
  sel.length == 36 && C.length == 44 && (List.range 44).all (slotP c sel C)

theorem certP_eq (c : Bool × Nat × Nat) (sel : List (List Nat)) (C : List (List (Nat × Nat))) :
    certP c sel C = certTC c sel (Uniform2752InteriorBandRates.bandTables (inputsL c) sel) C := by
  rw [← certF_eq]
  unfold certP certF slotP
  simp only [beq_self_eq_true, Bool.true_and]

end Uniform2752InteriorBandShardCert0210
