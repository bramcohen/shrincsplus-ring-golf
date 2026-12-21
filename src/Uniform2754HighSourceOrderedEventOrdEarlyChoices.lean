import Uniform2754HighSourceOrderedEventOrdEarlyActivity

/-! Enumerate active occurrences by local choices. Repeated entries
retain their multiplicity. Coefficient extraction enforces exactly
one active supplier for each requested pin. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

structure Choice where
  pins : List Pin
  cost : ℝ

namespace Choice

def atom (x : Choice) : PinFlow Pin := C x.cost * (x.pins.map X).prod

def both (x y : Choice) : Choice := ⟨x.pins ++ y.pins, x.cost * y.cost⟩

def idle : Choice := ⟨[],1⟩

theorem atom_idle : idle.atom = 1 := by simp [idle,atom]

theorem atom_both (x y : Choice) : (both x y).atom = x.atom * y.atom := by
  simp only [both, atom, List.map_append, List.prod_append, map_mul]
  ring

theorem monomial (l : List Pin) (A : Finset Pin) :
    (l.map X).prod.coeff A = if l.Nodup ∧ l.toFinset = A then 1 else 0 := by
  induction l generalizing A with
  | nil =>
    by_cases h : A = ∅
    · simp [h, one_coeff]
    · simp [one_coeff, h, Ne.symm h]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, X_mul_coeff, ih]
    simp only [List.nodup_cons, List.toFinset_cons]
    by_cases hp : p ∈ A
    · rw [if_pos hp]
      have e : (l.Nodup ∧ l.toFinset = A.erase p) ↔
          (p ∉ l ∧ l.Nodup) ∧ insert p l.toFinset = A := by
        constructor
        · rintro ⟨hn,he⟩
          refine ⟨⟨?_,hn⟩, ?_⟩
          · rw [← List.mem_toFinset,he]
            exact notMem_erase _ _
          rw [he,insert_erase hp]
        · rintro ⟨⟨hm,hn⟩,rfl⟩
          exact ⟨hn,(erase_insert (by simpa using hm : p ∉ l.toFinset)).symm⟩
      simp only [e]
    · have h : insert p l.toFinset ≠ A := fun he => hp (he ▸ mem_insert_self _ _)
      simp [hp,h]

def render (xs : List Choice) : PinFlow Pin := (xs.map atom).sum

def join (xs ys : List Choice) : List Choice :=
  xs.flatMap fun x => ys.map (both x)

theorem render_append (xs ys : List Choice) :
    render (xs ++ ys) = render xs + render ys := by simp [render]

theorem render_cons (x : Choice) (xs : List Choice) :
    render (x::xs) = atom x + render xs := by simp [render]

theorem render_map (x : Choice) (ys : List Choice) :
    render (ys.map (both x)) = x.atom * render ys := by
  induction ys with
  | nil => simp [render]
  | cons y ys ih => rw [List.map_cons, render_cons, ih, atom_both, render_cons, mul_add]

theorem render_join (xs ys : List Choice) :
    render (join xs ys) = render xs * render ys := by
  induction xs with
  | nil => simp [render,join]
  | cons x xs ih =>
    rw [show join (x::xs) ys = ys.map (both x) ++ join xs ys from rfl,
      render_append, render_map, ih, render_cons, add_mul]

def score (A : Finset Pin) (x : Choice) : ℝ :=
  if x.pins.Nodup ∧ x.pins.toFinset = A then x.cost else 0

theorem render_coeff (xs : List Choice) (A : Finset Pin) :
    (render xs).coeff A = (xs.map (Choice.score A)).sum := by
  induction xs with
  | nil => simp [render,zero_coeff]
  | cons x xs ih =>
    rw [render_cons, add_coeff, ih, atom, C_mul_coeff, monomial]
    simp [score]

end Choice

open Choice
variable {R : ℕ → Slice} {E : Field} {A : Finset Pin}

def choices (R : ℕ → Slice) (E : Field) (A : Finset Pin) :
    ℕ → ℕ → Site → Site → List Choice
  | 0, _, _, _ => []
  | m+1, t, x, c =>
    if c ∈ R (t+1) then [] else
    let a := choices R E A m (t+1) c (step c false)
    let b := choices R E A m (t+1) c (step c true)
    if (t+1,c) ∈ A then
      if (gates R A).legal t x c then
        (join (idle::a) (idle::b)).map (both ⟨[(t+1,c)], E t c⟩)
      else []
    else (a ++ b ++ join a b).map (both ⟨[], E t c⟩)

theorem render_choices (m t : ℕ) (x c : Site) :
    render (choices R E A m t x c) = live R E A m t x c := by
  induction m generalizing t x c with
  | zero => rfl
  | succ m ih =>
    have hn : render [] = 0 := rfl
    rw [choices,live]
    split_ifs <;> simp only [hn, render_map, render_join, render_cons, render_append,
      idle, map_one, mul_zero, ih, atom, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, mul_assoc]

theorem live_score (m t : ℕ) (x c : Site) :
    (live R E A m t x c).coeff A = ((choices R E A m t x c).map (Choice.score A)).sum := by
  rw [← render_choices, render_coeff]

namespace Choice

def combine : List (List Choice) → List Choice
  | [] => [idle]
  | xs :: xss => join xs (combine xss)

theorem render_combine (xss : List (List Choice)) :
    render (combine xss) = (xss.map render).prod := by
  induction xss with
  | nil => simp [combine, render, atom_idle]
  | cons xs xss ih => simp only [combine, render_join, ih, List.map_cons, List.prod_cons]

theorem render_product {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → List Choice) :
    render (combine (s.toList.map f)) = ∏ i ∈ s, render (f i) := by
  rw [render_combine, List.map_map]
  simp

end Choice

def launchChoices (R : ℕ → Slice) (E : Field) (A : Finset Pin) (N t : ℕ) (x : Site) :=
  combine ((kids {x}).toList.map fun c => idle :: choices R E A (N-(t+1)) t x c)

theorem render_launch (N t : ℕ) (x : Site) :
    render (launchChoices R E A N t x) =
      ∏ c ∈ kids {x}, (1 + live R E A (N-(t+1)) t x c) := by
  rw [launchChoices, render_product]
  simp only [render_cons, atom_idle, render_choices]

def forestChoices (R : ℕ → Slice) (E : Field) (A : Finset Pin) (N : ℕ) :=
  combine ((range N).toList.map fun t =>
    combine ((R t).toList.map (launchChoices R E A N t)))

theorem relaxed_score (N : ℕ) :
    relaxed R E N A = ((forestChoices R E A N).map (Choice.score A)).sum := by
  rw [← render_coeff, forestChoices, render_product, relaxed_live]
  simp only [render_product, render_launch]

#print axioms relaxed_score

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
