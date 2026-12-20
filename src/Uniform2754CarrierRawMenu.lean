import Uniform2754IncompleteKronecker
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-! Each raw word stores a dyadic fee and the three changes to the
census. Slot selection uses the opened count after all preceding marks. -/
namespace Uniform2754.CarrierRawMenu
open Polynomial IncompleteKronecker
noncomputable section

abbrev Slot := ℕ → List ℕ

def fee (w : ℕ) := w%16384 * 2^(w/16384%128)
def early (w : ℕ) := w/2^21%8
def returned (w : ℕ) := w/2^24%8
def marks (w : ℕ) := w/2^27%8

def code (j e l : ℕ) := j + 29 * (e + 29*l)

theorem unique {j e l j' e' l' : ℕ}
    (hj : j < 29) (he : e < 29) (hj' : j' < 29) (he' : e' < 29)
    (eq : code j e l = code j' e' l') : j = j' ∧ e = e' ∧ l = l' := by
  unfold code at eq
  omega

def indices (ws : List ℕ) :=
  ((ws.map marks).sum,(ws.map early).sum,(ws.map returned).sum)

def exponent (ws : List ℕ) :=
  code (indices ws).1 (indices ws).2.1 (indices ws).2.2

theorem exp_cons (w : ℕ) (ws : List ℕ) :
    exponent (w::ws) = code (marks w) (early w) (returned w) + exponent ws := by
  simp only [exponent,indices,List.map_cons,List.sum_cons,code]
  omega

def paths : List Slot → ℕ → List (List ℕ)
  | [], _ => [[]]
  | f::fs, a => (f a).flatMap fun w =>
      (paths fs (a+marks w)).map (List.cons w)

theorem path_length (fs : List Slot) (a : ℕ) (ws : List ℕ) (h : ws ∈ paths fs a) :
    ws.length = fs.length := by
  induction fs generalizing a ws with
  | nil => simp [paths] at h; simp [h]
  | cons f fs ih =>
    rw [paths,List.mem_flatMap] at h
    obtain ⟨w,_,hw⟩ := h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    simp [ih _ _ hu]

theorem index_lt (f : ℕ → ℕ) (hf : ∀ w, f w < 8) (ws : List ℕ)
    (len : ws.length ≤ 4) : (ws.map f).sum < 29 := by
  have h : (ws.map f).sum ≤ 7 * ws.length := by
    clear len
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have := hf w
      omega
  omega

theorem exp_iff (ws : List ℕ) (len : ws.length ≤ 4) (j e l : ℕ)
    (hj : j < 29) (he : e < 29) :
    exponent ws = code j e l ↔ indices ws = (j,e,l) := by
  constructor
  · intro h
    have hm := index_lt marks (fun w => Nat.mod_lt _ (by decide)) ws len
    have ha := index_lt early (fun w => Nat.mod_lt _ (by decide)) ws len
    obtain ⟨a,b,c⟩ := unique hm ha hj he h
    exact Prod.ext a (Prod.ext b c)
  · intro h
    rw [exponent,h]

def packed (B : ℕ) : List Slot → ℕ → ℕ
  | [], _ => 1
  | f::fs, a => ((f a).map fun w =>
      fee w * B^code (marks w) (early w) (returned w) * packed B fs (a+marks w)).sum

def price (B : ℕ) (ws : List ℕ) := (ws.map fee).prod * B^exponent ws

theorem price_cons (B w : ℕ) (ws : List ℕ) :
    price B (w::ws) = fee w * B^code (marks w) (early w) (returned w) * price B ws := by
  rw [price,price,exp_cons,pow_add,List.map_cons,List.prod_cons]
  ring

theorem packed_eq (B : ℕ) (fs : List Slot) (a : ℕ) :
    packed B fs a = ((paths fs a).map (price B)).sum := by
  induction fs generalizing a with
  | nil => simp [packed,paths,price,exponent,indices,code]
  | cons f fs ih =>
    rw [packed,paths]
    induction f a with
    | nil => simp
    | cons w ws hw =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,hw]
      rw [ih]
      simp only [List.map_map,Function.comp_def,price_cons]

      congr 1
      induction paths fs (a+marks w) with
      | nil => simp
      | cons u us hu => simp only [List.map_cons,List.sum_cons,mul_add,hu]

def wordPoly (ws : List ℕ) : ℕ[X] := C (ws.map fee).prod * X^exponent ws

def series (ps : List (List ℕ)) := (ps.map wordPoly).sum

theorem eval_series (B : ℕ) (ps : List (List ℕ)) :
    (series ps).eval B = (ps.map (price B)).sum := by
  induction ps with
  | nil => simp [series]
  | cons u us ih =>
    unfold series at *
    rw [List.map_cons,List.sum_cons,eval_add,ih]
    simp only [List.map_cons,List.sum_cons,price,wordPoly,eval_mul,eval_C,eval_pow,eval_X]

def bucket (ps : List (List ℕ)) (j e l : ℕ) :=
  (ps.map fun ws => if indices ws = (j,e,l) then (ws.map fee).prod else 0).sum

theorem coeff_series (ps : List (List ℕ)) (len : ∀ ws ∈ ps, ws.length ≤ 4)
    (j e l : ℕ) (hj : j < 29) (he : e < 29) :
    (series ps).coeff (code j e l) = bucket ps j e l := by
  induction ps with
  | nil => simp [series,bucket]
  | cons u us ih =>
    have hu := len u (by simp)
    have ht : ∀ ws ∈ us, ws.length ≤ 4 := fun ws h => len ws (by simp [h])
    unfold series bucket at *
    rw [List.map_cons,List.sum_cons,coeff_add,ih ht,wordPoly,coeff_C_mul_X_pow,
      List.map_cons,List.sum_cons]
    simp only [eq_comm (a := code j e l),exp_iff u hu j e l hj he]

theorem read_bucket (fs : List Slot) (a B : ℕ) (len : fs.length ≤ 4)
    (cap : packed 1 fs a < B) (j e l : ℕ) (hj : j < 29) (he : e < 29) :
    packed B fs a / B^code j e l % B = bucket (paths fs a) j e l := by
  have lens : ∀ ws ∈ paths fs a, ws.length ≤ 4 := by
    intro ws hw
    rwa [path_length fs a ws hw]
  rw [packed_eq,← eval_series,← coeff_series _ lens j e l hj he]
  apply kron_decode
  rwa [eval_series,← packed_eq]

#print axioms read_bucket
#print axioms packed_eq
end
end Uniform2754.CarrierRawMenu
