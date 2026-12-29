import RetainRankDot2752

namespace RetainPacked2752.RankDot
open Finset RetainBatch2752
set_option autoImplicit false
set_option exponentiation.threshold 2048

def dest (q c : ℕ) (w : State) (h : Bool) (t : Fin 4) (s : ℕ) : Output :=
  (h, step w q c s (if s=c then 0 else t.val))

def scatter (c : ℕ) (f : ℕ → Output) (v : Vec) :=
  concat (fun s => single (f s) (v s)) (c+1)

theorem scatter_eq (F : Price) (c : ℕ) (f : ℕ → Output) (v : Vec) :
    value (priceAt F) (scatter c f v) =
      ∑ s ∈ range (c+1), v s * priceAt F (f s) := by
  simp only [scatter, concat_eq, single_eq, Products.add_eq]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : v s = 0 <;> simp [pay,h]

theorem tag_eq (F : Price) (q c : ℕ) (w : State) (h : Bool) (t : Fin 4) (A : ℕ) :
    value (priceAt F) (emitTag q c w h t A) =
      ∑ s ∈ range (c+1), read 1363 s A * priceAt F (dest q c w h t s) := by
  by_cases ha : A = 0
  · simp [emitTag, ha, value, read]
  rw [emitTag, if_neg ha]
  exact scatter_eq F c (dest q c w h t) (fun s => read 1363 s A)

def together (q c n : ℕ) (w : State) (V : Vec) (A : ℕ → Bool → Fin 4 → ℕ)
    (h : Bool) (t : Fin 4) :=
  scatter c (dest q c w h t) (dots n c V (fun s e => read 1363 s (A e h t)))

theorem together_eq (F : Price) (q c n : ℕ) (w : State) (V : Vec)
    (A : ℕ → Bool → Fin 4 → ℕ) (h : Bool) (t : Fin 4) :
    value (priceAt F) (together q c n w V A h t) =
      ∑ e ∈ range (n+1), V e * value (priceAt F) (emitTag q c w h t (A e h t)) := by
  simp only [together, scatter_eq, tag_eq]
  exact exchange n c V _ (fun s => priceAt F (dest q c w h t s))

def allTags (q c n : ℕ) (w : State) (V : Vec) (M : ℕ) (A : ℕ → Bool → Fin 4 → ℕ) :=
  let part := fun h =>
    let f := together q c n w V A h
    f 0 ++ f 1 ++ f 2 ++ f 3
  scale M (part true ++ part false)


theorem allTags_eq (F : Price) (q c n : ℕ) (w : State) (V : Vec)
    (M : ℕ) (A : ℕ → Bool → Fin 4 → ℕ) :
    value (priceAt F) (allTags q c n w V M A) =
      value (priceAt F) (concat (fun e => scale (V e) (emit q c w M (A e))) (n+1)) := by
  simp only [allTags, concat_eq, Products.add_eq, emit, scale_eq, append_eq, together_eq]
  simp only [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [Nat.mul_left_comm (V e) M]
  simp only [Nat.mul_add]

end RetainPacked2752.RankDot
