import Uniform2752InteriorBandDirectRates

/-! Share flag-independent guard tests. See InteriorDirectSlots2752.md. -/
namespace Uniform2752InteriorBandRates
open Word
set_option autoImplicit false

def prepared (K : Consts) (I : Inputs) (T : Tables) (v : Cache.Donors) (s b : Nat) :=
  if (basic I.u I.q s).1 = 0 then 1
  else if K.u = 32 ∧ K.alpha = 33554432 ∧ s < 46 ∧ 0 < (flagRational I s).2 ∧
      (flagData I T v s b).2 < radix then
    Nat.add (flagData I T v s b).1 1
  else 0

def preparedSite (K : Consts) (I : Inputs) (T : Tables) (v : Cache.Donors) (s b f : Nat) :=
  let z := prepared K I T v s b
  if Nat.beq z 0 || Nat.ble 8 f then siteF K I T v s b f
  else Nat.shiftRight (read (Nat.sub z 1) f) 20

theorem preparedSite_eq : preparedSite = flagSite := by
  funext K I T v s b f
  by_cases h : (basic I.u I.q s).1 = 0
  · simp only [preparedSite,prepared,flagSite,siteF,h,if_true]
    split
    · rfl
    · change ((0 >>> (f*48)) % radix) >>> 20 = 0
      simp [Nat.shiftRight_eq_div_pow]
  by_cases hf : f < 8
  · simp only [preparedSite,prepared,flagSite,h,if_false,hf,true_and,Bool.or_eq_true,
      Nat.beq_eq,Nat.ble_eq,Nat.not_le.mpr hf,or_false]
    by_cases g : K.u = 32 ∧ K.alpha = 33554432 ∧ s < 46 ∧ 0 < (flagRational I s).2 ∧
        (flagData I T v s b).2 < radix
    · simp only [g,true_and,if_true,show ∀ x : Nat, Nat.add x 1 ≠ 0 from fun x => Nat.succ_ne_zero x,
        if_false,show ∀ x : Nat, Nat.sub (Nat.add x 1) 1 = x from fun x => rfl]
    · simp only [g,if_false,if_true]
  · simp only [preparedSite,flagSite,h,if_false,hf,false_and,and_false,Bool.or_eq_true,
      Nat.ble_eq,Nat.le_of_not_lt hf,or_true,if_true]

def guardPer (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (D : Descriptor) (T : Tables) (sel : List (List Nat)) (t : Nat) :
    List (List Nat × (Nat × Nat)) :=
  let block := t / 4
  if t = I.j then List.replicate 8 (zero10, (K.cost, K.unit))
  else
    (rowFlags block).map fun flags =>
      let stop := if t < I.j then t + 2 else min 46 (t + 10)
      let v := (List.range (stop - t)).map fun i => preparedSite K I T sel (t + i) block flags
      if t < I.j then
        let count := (v.filter (· ≠ 0)).length
        let a := (if count = 2 then [K.alpha / 2, K.alpha / 2] else [0, if count = 0 then 0 else K.alpha]) ++
          List.replicate 8 0
        (a, (cdiv (vmax v * count * K.cost) K.unit, vmax v))
      else if t ≤ 35 then
        tenSite K P (D (I.cover.getD t 0)) (fun i => preparedSite K I T sel (t+i) block flags)
      else
        (zero10, (complete K.cost K.unit (44 - t) (vmax (v.drop 2)) + cdiv ((v.take 2).foldl (· + ·) 0 * K.cost) K.unit,
          vmax v))

def slotG (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) (T : Tables) (sel : List (List Nat)) (t : Nat) :=
  if t < I.j then
    (rowFlags (t/4)).map fun f =>
      earlyPair K (preparedSite K I T sel (t+0) (t/4) f) (preparedSite K I T sel (t+1) (t/4) f)
  else guardPer K P I D T sel t

def advanceG (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) (A : Forward) (t : Nat) : Forward :=
  let p := slotG K P I D (padded I A t) A.state.sel t
  let v := if t ≤ 35 then A.state.sel ++ [donors (p.map (·.1))] else A.state.sel
  let charges := A.state.charges ++ [p.map (·.2)]
  let T := if t ≤ 35 then pushN I A.tables v t else A.tables
  ⟨⟨v,charges⟩,T⟩

def forwardG (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) :=
  (List.range 44).foldl (advanceG K P I D) emptyForward

def ratesG (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (D : Descriptor) :=
  let A := forwardG K P I D
  finishFT K I A.tables A.state.sel A.state.charges

theorem ratesG_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) : ratesG K P I D = ratesF K P I D := by
  have e : advanceG K P I D = advanceD K P I D := by
    funext A t
    simp only [advanceG,advanceD,slotG,directPer,guardPer,perFT,preparedSite_eq]
  rw [← ratesD_eq]
  simp only [ratesG,forwardG,ratesD,forwardD,e]

#print axioms ratesG_eq
end Uniform2752InteriorBandRates
