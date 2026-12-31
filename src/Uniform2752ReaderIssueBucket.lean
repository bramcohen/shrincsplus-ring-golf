import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Basic

/-! ReaderIssueBuckets2752 §§1,3. At the indexed root the *pending*
entry is included in the reference bound. The old chain is therefore
strictly shorter than 256, even on the last successful append. -/
namespace Uniform2752.Reuse.Mask.LogRows.Indexed
set_option autoImplicit false
variable {V K : Type} [DecidableEq K] (tag : V → K)

def chain (xs : List V) (k : K) := xs.filter fun x => decide (tag x = k)

def Safe (xs : List V) : Prop :=
  xs.Nodup ∧ ∀ k, (chain tag xs k).length < 257

theorem pending {xs ys : List V} {x : V} (h : Safe tag (xs ++ x :: ys)) :
    (chain tag xs (tag x)).length < 256 ∧ x ∉ xs := by
  have len := h.2 (tag x)
  simp only [chain, List.filter_append, List.filter_cons, decide_true, if_true,
    List.length_append, List.length_cons] at len
  constructor
  · unfold chain
    omega
  · exact fun hx => (List.nodup_append.mp h.1).2.2 x hx x (by simp) rfl

def insert (old : K → List V) (x : V) (k : K) :=
  if tag x = k then old k ++ [x] else old k

theorem insert_chain (xs : List V) (x : V) :
    insert tag (chain tag xs) x = chain tag (xs ++ [x]) := by
  funext k
  by_cases h : tag x = k <;> simp [insert, chain, h]

/-- Append at the null tail. A stopped scan retains the suffix of
the opposite chain and never needs a fresh lookup of its head. -/
inductive Builds : List V → (K → List V) → Prop where
  | empty : Builds [] (fun _ => [])
  | push {xs table x} : Builds xs table → x ∉ xs → (table (tag x)).length < 256 →
      Builds (xs ++ [x]) (insert tag table x)

theorem build_from {xs ys : List V} (h : Safe tag (xs ++ ys))
    (start : Builds tag xs (chain tag xs)) :
    Builds tag (xs ++ ys) (chain tag (xs ++ ys)) := by
  induction ys generalizing xs with
  | nil => simpa using start
  | cons x ys ih =>
    obtain ⟨len,absent⟩ := pending tag h
    have b : Builds tag (xs ++ [x]) (chain tag (xs ++ [x])) := by
      rw [← insert_chain]
      exact .push start absent len
    simpa using ih (xs := xs ++ [x]) (by simpa using h) b

theorem build {xs : List V} (h : Safe tag xs) : Builds tag xs (chain tag xs) := by
  simpa using build_from tag (xs := []) (ys := xs) (by simpa using h) .empty

theorem saved (xs : List V) (k : K) (j : ℕ) :
    (chain tag xs k).take j ++ (chain tag xs k).drop j =
      xs.filter (fun x => decide (tag x = k)) :=
  List.take_append_drop _ _

end Uniform2752.Reuse.Mask.LogRows.Indexed
