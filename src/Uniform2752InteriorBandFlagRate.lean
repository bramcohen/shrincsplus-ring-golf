import Uniform2752InteriorBandRates
import Mathlib

namespace Uniform2752InteriorBandRates
set_option autoImplicit false


section
def merge (u v : List ℕ) := (u.zip v).map fun p => max p.1 p.2

theorem merge_spec {u v : List ℕ} (hu : u.length = 10) (hv : v.length = 10) :
    (merge u v).length = 10 ∧ ∀ i, u.getD i 0 ≤ (merge u v).getD i 0 ∧
      v.getD i 0 ≤ (merge u v).getD i 0 := by
  have h : (merge u v).length = 10 := by simp [merge,hu,hv]
  refine ⟨h,fun i => ?_⟩
  by_cases hi : i < 10
  · rw [List.getD_eq_getElem u _ (by omega),List.getD_eq_getElem v _ (by omega),
      List.getD_eq_getElem (merge u v) _ (by omega)]
    unfold merge
    rw [List.getElem_map,List.getElem_zip]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  simp [List.getD,List.getElem?_eq_none (show u.length ≤ i by omega),
    List.getElem?_eq_none (show v.length ≤ i by omega)]

private theorem scan (u : List ℕ) (vs : List (List ℕ)) (hu : u.length = 10)
    (ok : ∀ v ∈ vs, v.length = 10) :
    (vs.foldl merge u).length = 10 ∧
      ∀ v ∈ u :: vs, ∀ i, v.getD i 0 ≤ (vs.foldl merge u).getD i 0 := by
  induction vs generalizing u with
  | nil => simp [hu]
  | cons v vs ih =>
    obtain ⟨h,up⟩ := merge_spec hu (ok v (by simp))
    obtain ⟨e,le⟩ := ih _ h (fun w hw => ok w (by simp [hw]))
    rw [List.foldl_cons]
    refine ⟨e,fun w hw i => ?_⟩
    have m := le _ (List.mem_cons_self ..) i
    rcases List.mem_cons.mp hw with rfl|hw
    · exact (up i).1.trans m
    rcases List.mem_cons.mp hw with rfl|hw
    · exact (up i).2.trans m
    exact le w (List.mem_cons_of_mem _ hw) i

theorem zmax_spec (vs : List (List ℕ)) (ok : ∀ v ∈ vs, v.length = 10) :
    (zmax vs).length = 10 ∧ ∀ v ∈ vs, ∀ i, v.getD i 0 ≤ (zmax vs).getD i 0 := by
  cases vs with
  | nil => simp [zmax,zero10]
  | cons u vs => exact scan u vs (ok u (by simp)) (fun v hv => ok v (by simp [hv]))
end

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

end Uniform2752InteriorBandRates
