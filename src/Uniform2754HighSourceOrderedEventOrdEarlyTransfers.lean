import Uniform2754HighSourceOrderedEventOrdEarlyPaths
import Uniform2754HighSourceOrderedEventOrdEarlyFactors
import Uniform2754HighSourceOrderedEventOrdEarlyGate

/-! Interpret the first, intermediate and final transfer tables
uniformly. An absent boundary means the vacant state. -/
namespace Uniform2754.EarlyReplay.Scan
open Table Digit
noncomputable section

def boundary (u : Env) : Option ℕ → State
  | none => 0
  | some i => match u i with
    | low => 0
    | mid => 1
    | high => 2

structure Input where
  first : Option ℕ
  last : Option ℕ
  flag : Option ℕ
  scope : Scope
  coeff : Bool → State → State → ℕ

def Input.value (x : Input) (u : Env) :=
  x.coeff (Gate.get u x.flag) (boundary u x.first) (boundary u x.last)

def Input.factor (x : Input) := build x.value x.scope (fun _ => low)

def atState (l : Scope) (u : Env) (i : Option ℕ) (a : State) : Prop :=
  (∀ j, i = some j → (j,true) ∈ l) ∧ boundary u i = a

theorem boundary_agree {l : Scope} {u w : Env} {i : Option ℕ} {a : State}
    (h : atState l u i a) (he : ∀ j t, (j,t) ∈ l → w j = u j) :
    boundary w i = a := by
  rw [← h.2]
  cases i with
  | none => rfl
  | some i => simp only [boundary,he i true (h.1 i rfl)]

def Covers (s : ℕ) (u : Env) (x : Input) (m : Matrix) (a b : State) : Prop :=
  admissible u x.scope ∧ atState x.scope u x.first a ∧ atState x.scope u x.last b ∧
    ∃ f, Gate.matchesBit x.scope u x.flag f ∧ m a b * s ≤ (x.coeff f a b : ℝ)

variable {s : ℕ} {u : Env}

theorem single {x : Input} {m : Matrix} {a b : State} (hs : 0 < s)
    (h : Covers s u x m a b) : m a b ≤ (read u x.factor : ℝ) / s := by
  obtain ⟨ha,hx,hy,f,hf,hm⟩ := h
  have hv (w : Env) (he : ∀ j t, (j,t) ∈ x.scope → w j = u j) :
      x.value w = x.coeff f a b := by
    rw [Input.value,Gate.agrees hf he,boundary_agree hx he,boundary_agree hy he]
  rw [Input.factor,compile_read _ _ _ _ ha (fun w h => (hv w h).trans (hv u (by simp)).symm),
    hv u (by simp), le_div_iff₀ (by positivity)]
  exact hm

variable {X : Type} (K : X → Matrix)

def Fits (s : ℕ) (u : Env) : (n : ℕ) → (Fin (n+1) → X) → (Fin n → State) →
    State → State → List Input → Prop
  | 0, f, _, a, b, [x] => Covers s u x (K (f 0)) a b
  | n+1, f, σ, a, b, x::xs =>
    Covers s u x (K (f 0)) a (σ 0) ∧
      Fits s u n (fun i => f i.succ) (fun i => σ i.succ) (σ 0) b xs
  | _, _, _, _, _, _ => False

theorem path_bound (hs : 0 < s) (hn : ∀ x i j, 0 ≤ K x i j)
    {n : ℕ} {f : Fin (n+1) → X} {σ : Fin n → State} {a b : State} {xs : List Input}
    (h : Fits K s u n f σ a b xs) :
    pathCost K n f σ a b ≤ normalized s u (xs.map Input.factor) := by
  induction n generalizing a xs with
  | zero =>
    match xs with
    | [x] => simpa [normalized,pathCost] using single hs (show Covers s u x (K (f 0)) a b from h)
    | [] => exact False.elim h
    | _::_::_ => exact False.elim h
  | succ n ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x xs =>
      rw [Fits] at h
      rw [pathCost]
      have ht := ih h.2
      have hx := single hs h.1
      unfold normalized at ht ⊢
      simp only [List.map_cons,List.prod_cons]
      exact mul_le_mul hx ht (pathCost_nn K hn _ _ _ _ _) ((hn _ _ _).trans hx)

#print axioms path_bound
end
end Uniform2754.EarlyReplay.Scan
