import Uniform2752AnswerJoins
import Mathlib.Data.Fintype.EquivFin

/-! Total outside-view selection for a charged join. On a malformed
input list choose a fixed set of legal slots on its own side. -/

namespace Uniform2752.JoinSelect
open Uniform2752.JoinTails Alias29.Contest Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {B X : Type} [Fintype B]
abbrev Pos (B : Type) [Fintype B] := Fin (Fintype.card (Bool × B))

def side (s : Bool) : B ↪ Pos B where
  toFun b := Fintype.equivFin (Bool × B) (s,b)
  inj' _ _ e := congrArg Prod.snd ((Fintype.equivFin (Bool × B)).injective e)

abbrev pool (q : (Bool × B) ↪ X) : Pool X where
  width := 120
  wide := by decide
  fits := by decide
  count := Fintype.card (Bool × B)
  addr := (Fintype.equivFin (Bool × B)).symm.toEmbedding.trans q

theorem low (q : (Bool × B) ↪ X) (g : X → BitVec 256) (s : Bool) (b : B) :
    ((pool q).low g (side s b)).val = (g (q (s,b))).toNat % 2^120 := by
  rw [Pool.low_val]
  change (g (q ((Fintype.equivFin (Bool × B)).symm (Fintype.equivFin _ (s,b))))).toNat % 2^120 = _
  rw [Equiv.symm_apply_apply]


def expose (q : (Bool × B) ↪ X) (v : (pool q).View) : Outside q :=
  fun x => v.1 ⟨x.val, fun ⟨i,h⟩ => x.property ⟨(Fintype.equivFin _).symm i,h⟩⟩

theorem expose_view (q : (Bool × B) ↪ X) (g : X → BitVec 256) :
    expose q ((pool q).view g) = fun x => g x.val := rfl

variable (i : Fin 3) (d : Fin 8)
abbrev size := (widths i).get d.succ

theorem size_le : size i d ≤ 10988 := by
  revert i d
  decide +kernel

variable [DecidableEq B] (spare : Fin 10988 ↪ B)

def chosen (L : List B) : Finset B :=
  if L.toFinset.card = size i d then L.toFinset else
    univ.map ((⟨fun j : Fin (size i d) => j.castLE (size_le i d),
      fun _ _ e => Fin.ext (congrArg (fun i : Fin 10988 => i.val) e)⟩ : Fin (size i d) ↪ Fin 10988).trans spare)

omit [Fintype B] in
theorem chosen_size (L : List B) : (chosen i d spare L).card = size i d := by
  unfold chosen
  split
  · assumption
  · simp

def fixed (L R : List B) : Fixed i d (Fintype.card (Bool × B)) where
  left := (chosen i d spare L).map (side false)
  right := (chosen i d spare R).map (side true)
  left_size := by rw [card_map, chosen_size]
  right_size := by rw [card_map, chosen_size]
  disjoint := by
    apply disjoint_left.mpr
    intro z a b
    obtain ⟨x,_,rfl⟩ := mem_map.mp a
    obtain ⟨y,_,e⟩ := mem_map.mp b
    have h : (true,y) = (false,x) := (Fintype.equivFin (Bool × B)).injective e
    simp at h

variable (q : (Bool × B) ↪ X) (lists : Outside q → Bool → List B)

def reads : Reads X i d where
  pool := pool q
  select v := fixed i d spare (lists (expose q v) false) (lists (expose q v) true)

theorem chosen_eq {A : List B} (hn : A.Nodup) (hl : A.length = size i d) (s : Bool) :
    (chosen i d spare A).map (side s) = (A.map (side s)).toFinset := by
  rw [chosen, if_pos ((List.toFinset_card_of_nodup hn).trans hl)]
  ext x
  simp only [mem_map, List.mem_toFinset, List.mem_map]

#print axioms low
theorem short_iff (g : X → BitVec 256) (L R : List B)
    (ls : lists (fun x => g x.val) false = L) (rs : lists (fun x => g x.val) true = R)
    (hl : L.Nodup) (hr : R.Nodup) (nl : L.length = size i d) (nr : R.length = size i d) :
    (reads i d spare q lists).short g ↔
      ShrincsGolfCandidate.Match.cntS (fun v : Fin (2^120) => v.val % (moduli i).get d)
        (L.map (side false)).toFinset (R.map (side true)).toFinset ((pool q).low g) <
      (widths i).get d.castSucc := by
  simp only [Reads.short, reads, expose_view, ls, rs, Fixed.short, fixed,
    chosen_eq i d spare hl nl false, chosen_eq i d spare hr nr true]

#print axioms short_iff
#print axioms expose_view
#print axioms chosen_eq
#print axioms reads
end
end Uniform2752.JoinSelect
