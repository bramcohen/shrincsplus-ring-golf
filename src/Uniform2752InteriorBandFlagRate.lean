import Uniform2752InteriorBandZmax

/-! Expose each flag's entry of per. The position in the
selection certificate and the position in the list of charges
refer to the same computation. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

abbrev Entry := List ℕ × (ℕ × ℕ)

def window (K : Consts) (I : Inputs) (sel : List (List ℕ)) (t f : ℕ) :=
  let stop := if t < I.j then t + 2 else min 46 (t + 10)
  (List.range (stop - t)).map fun i => site K I sel (t+i) (t/4) f false

def adjusted (K : Consts) (v : List ℕ) :=
  let x := v.getD 9 0 :: (List.range 7).map fun i => max (v.getD (8-i) 0) (v.getD (9-i) 0)
  ((v.take 2) ++ x).map (max K.u)

def firstTwo (K : Consts) (v : List ℕ) : Entry :=
  let count := (v.filter (· ≠ 0)).length
  let a := (if count = 2 then [K.alpha/2,K.alpha/2] else [0,if count = 0 then 0 else K.alpha]) ++
    List.replicate 8 0
  (a,cdiv (vmax v * count * K.cost) K.unit,vmax v)

def lastFew (K : Consts) (t : ℕ) (v : List ℕ) : Entry :=
  (zero10,complete K.cost K.unit (44-t) (vmax (v.drop 2)) +
    cdiv ((v.take 2).foldl (· + ·) 0 * K.cost) K.unit,vmax v)

variable (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (sel : List (List ℕ))

def entry (t f : ℕ) : Entry :=
  if t = I.j then (zero10,K.cost,K.unit)
  else
    let v := window K I sel t f
    if t < I.j then firstTwo K v
    else if t ≤ 35 then
      let r := Uniform2752InteriorBandPrice.price P (I.tariffOf (I.cover.getD t 0)) (adjusted K v)
      (r.1,r.2,vmax v)
    else lastFew K t v

theorem per_map (t : ℕ) :
    per K P I sel t = (List.range 8).map (fun f => entry K P I sel t f) := by
  by_cases e : t = I.j
  · simp only [per,entry,if_pos e]
    rfl
  simp only [per,entry,if_neg e]
  rfl

theorem entry_len (shape : P.shape.length = 8) (t f : ℕ) :
    (entry K P I sel t f).1.length = 10 := by
  unfold entry
  dsimp only
  split
  · simp [zero10]
  split
  · unfold firstTwo
    dsimp only
    split <;> simp
  split
  · have len : (window K I sel t f).length = 10 := by
      simp only [window,List.length_map,List.length_range]
      split <;> omega
    have h : (adjusted K (window K I sel t f)).length = 10 := by simp [adjusted,len]
    simp [Uniform2752InteriorBandPrice.price,shape,h]
  simp [lastFew,zero10]

#print axioms per_map
#print axioms entry_len
end Uniform2752InteriorBandRates
