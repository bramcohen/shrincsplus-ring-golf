import Uniform2752InteriorJointTokenTable
import Alias29Paths

/-! JointRankAtoms2752. -/
namespace Uniform2752InteriorBandCore.Exact
open Short2755.Primary.RootGame.Alias29.Paths
noncomputable section
set_option autoImplicit false
def four (a b c d : Bool) : Fin 16 :=
  ⟨(a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat) % 16, Nat.mod_lt _ (by decide)⟩

private theorem fourBit : ∀ (a b c d : Bool) (j : Fin 4),
    (four a b c d).val.testBit j.val =
      (if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c else d) := by
  decide +kernel

def live (r : Nat) (u : Fin 16) (j : Nat) : Bool :=
  decide (r ≤ j ∧ ∀ i : Fin 4, r ≤ i.val → i.val < j → u.val.testBit i.val = false)

def unresolved (b : Nat) (a y : Fin (radix b)) (r : Nat) (u : Fin 16) (j : Nat) :=
  !live r u j || (!u.val.testBit j && decide (digitAt b y (4*b+j) < digitAt b a (4*b+j)))

def rankAtom (b : Nat) (a y : Fin (radix b)) (r : Nat) (u : Fin 16) : Atom :=
  let f := unresolved b a y r u
  (four (f 0) (f 1) (f 2) (f 3), (live r u 4).toNat, 1)

theorem rankBit (b : Nat) (a y : Fin (radix b)) (r : Nat) (u : Fin 16)
    (j : Fin 4) :
    (rankAtom b a y r u).1.val.testBit j.val = unresolved b a y r u j.val := by
  simp only [rankAtom, fourBit]
  have h := j.isLt
  repeat' first | split | (apply congrArg (unresolved b a y r u); omega)

def rankToken (b : Nat) (a : Fin (radix b)) (r : Nat) :=
  (List.finRange (radix b)).flatMap fun y =>
    (List.finRange 16).map (rankAtom b a y r)

private theorem unresolved_congr {b b' : Nat}
    (hr : radix b = radix b') (hl : lookup b = lookup b')
    (a y : Fin (radix b)) (r : Nat) (u : Fin 16) (j : Nat) :
    unresolved b a y r u j =
      unresolved b' (Fin.cast hr a) (Fin.cast hr y) r u j := by
  have off : (4 * b + j) % 4 = (4 * b' + j) % 4 := by
    simp only [Nat.mul_add_mod_self_left]
  simp only [unresolved, digitAt, Fin.val_cast, hl, off]

private theorem rankAtom_congr {b b' : Nat}
    (hr : radix b = radix b') (hl : lookup b = lookup b')
    (a y : Fin (radix b)) (r : Nat) (u : Fin 16) :
    rankAtom b a y r u =
      rankAtom b' (Fin.cast hr a) (Fin.cast hr y) r u := by
  simp only [rankAtom, unresolved_congr hr hl]

private theorem castFinRange {n m : Nat} (h : n = m) :
    (List.finRange n).map (Fin.cast h) = List.finRange m := by
  subst m
  simp only [Fin.cast_refl, List.map_id]

/-- A block representative with the same radix and lookup preserves
the ordered rank-token list after casting the rank to the new radix. -/
theorem rankToken_congr {b b' : Nat}
    (hr : radix b = radix b') (hl : lookup b = lookup b')
    (a : Fin (radix b)) (r : Nat) :
    rankToken b a r = rankToken b' (Fin.cast hr a) r := by
  unfold rankToken
  rw [← castFinRange hr, List.flatMap_map]
  apply congrArg (List.flatMap · (List.finRange (radix b)))
  funext y
  change (List.finRange 16).map (rankAtom b a y r) =
    (List.finRange 16).map (rankAtom b' (Fin.cast hr a) (Fin.cast hr y) r)
  apply List.map_congr_left
  exact fun u _ => rankAtom_congr hr hl a y r u

/-- The same substitution preserves every ordered list formed blockwise from
the rank tokens, including the exact atoms used by the canonical tail. -/
theorem rankToken_flatMap_congr {α : Type} {b b' : Nat}
    (hr : radix b = radix b') (hl : lookup b = lookup b')
    (rows : (Nat → List Atom) → List α) :
    (List.finRange (radix b)).flatMap (fun a => rows (rankToken b a)) =
      (List.finRange (radix b')).flatMap (fun a => rows (rankToken b' a)) := by
  rw [← castFinRange hr, List.flatMap_map]
  apply congrArg (List.flatMap · (List.finRange (radix b)))
  funext a
  exact congrArg rows (funext (rankToken_congr hr hl a))

#print axioms rankToken_congr
#print axioms rankToken_flatMap_congr

private theorem ones {α : Type} (l : List α) : (l.map (fun _ => 1 : α → Nat)).sum = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_comm]

private theorem tokenWeight (b : Nat) (a : Fin (radix b)) (r : Nat)
    (l : List (Fin (radix b))) :
    weight (l.flatMap fun y => (List.finRange 16).map (rankAtom b a y r)) = 16*l.length := by
  induction l with
  | nil => simp [weight]
  | cons y l ih =>
    have add (xs ys : List Atom) : weight (xs ++ ys) = weight xs + weight ys := by simp [weight]
    have e : weight ((List.finRange 16).map (rankAtom b a y r)) = 16 := by
      simp only [weight, List.map_map, Function.comp_def,rankAtom,ones,List.length_finRange]
    rw [List.flatMap_cons,add,e,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem rankTokens (b : Nat) (M : MaskIn) (hn : M.n = radix b) :
    Tokens M (List.finRange (radix b)) (fun _ => 1) (rankToken b) := by
  constructor
  · rw [ones,List.length_finRange,hn]
  · intro t _ r _
    unfold rankToken
    rw [tokenWeight,List.length_finRange,hn]; exact Nat.le_refl _
  · intro t _ r _ x hx
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
    exact Bool.toNat_le _
#print axioms rankBit
#print axioms rankTokens

theorem rankOpen (b : Nat) (a y : Fin (radix b)) (r : Nat) (u : Fin 16)
    (j : Fin 4) (center diff : Prop) (helper target : Nat)
    (hc : center ↔ live r u j.val = true)
    (hd : diff ↔ u.val.testBit j.val = true)
    (hy : helper = digitAt b y (4*b+j.val)) (ha : target = digitAt b a (4*b+j.val)) :
    (rankAtom b a y r u).1.val.testBit j.val = true ↔ ¬ (center ∧ (diff ∨ target ≤ helper)) := by
  rw [rankBit,hc,hd,hy,ha]
  cases h : live r u j.val <;> cases e : u.val.testBit j.val <;>
    simp [unresolved,h,e,Nat.not_le]
#print axioms rankOpen

theorem rankTable (b : Nat) (K : Consts) (M : MaskIn) (hn : M.n = radix b)
    (hk : 0 < M.k) (hs : 0 < size K M) (ha : 0 < M.after) (hf : M.force ≤ 4) :
    masks K (groups (fun _ => List.finRange (radix b))
      (fun i a => profile (rankToken b a) 1 i)) M =
    some (ideal K M (fun c m => trim M.after ((List.finRange (radix b)).flatMap
      (fun a => block M (rankToken b a) 1 c m)))) :=
  tokenTable K M _ _ _ (by rw [hn]; exact (limits b).1) hk hs ha hf (rankTokens b M hn)
#print axioms rankTable
end
end Uniform2752InteriorBandCore.Exact
