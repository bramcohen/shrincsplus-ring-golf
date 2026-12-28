import Uniform2752JoinClean

/-! The packed internal packet and the two little-endian words of a
completed value, expressed using the same one-block table as the scan. -/

namespace Uniform2752.JoinWords
open Uniform2752.JoinPackets Uniform2752.JoinProducer Uniform2752.JoinClean
open ShrincsGolf
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem value (v : Value) :
    v.val = (node v).1.toNat + 2^64 * (node v).2.toNat := by
  exact congrArg Fin.val ((finProdFinEquiv (m := 2^64) (n := 2^64)).apply_symm_apply v).symm

theorem node_of {v : Value} {lo hi : PacketWord}
    (h : v.val = lo.toNat + 2^64 * hi.toNat) : node v = (lo,hi) := by
  have e := value v
  have := (node v).1.isLt
  have := lo.isLt
  apply Prod.ext <;> apply BitVec.eq_of_toNat_eq <;> dsimp only <;> omega

def oneBlock (q : Query → BitVec 256) : G := fun x => q ⟨0,x⟩

def fields (header tree xl xh yl yh : PacketWord) : Nat → PacketWord
  | 0 => header
  | 1 => tree
  | 2 => xl
  | 3 => xh
  | 4 => yl
  | 5 => yh
  | _ => 0

theorem ordered (p : Producer) (x y : Value) :
    fields (.ofNat 64 (header p (pack x y))) p.tree
      (node x).1 (node x).2 (node y).1 (node y).2 = words p (pack x y) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | j+8 =>
    change 0 = (if h : j+6 < 6 then (pack x y).2.2 ⟨j+6,h⟩ else 0)
    rw [dif_neg (by omega)]

theorem decoded (T : Tree) (f : Tree.Prepare) (q : Query → BitVec 256) (j : Nat)
    (x y : Value) (w : Nat → PacketWord)
    (same : w = words (T.producer j) (pack x y)) :
    decode T j (q (mkQuery 1 le_rfl w)) =
      (scan T f).read (oneBlock q) j (pack x y) := by
  subst w
  rfl

theorem fresh {X : Type} {xs : List X} {read : X → Value} {x : X}
    (nd : ((xs ++ [x]).map read).Nodup) (i : Nat) (hi : i < xs.length) :
    read xs[i] ≠ read x := by
  rw [List.map_append,List.map_singleton] at nd
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem (List.getElem_mem hi)) _ (by simp)

#print axioms node_of
#print axioms ordered
#print axioms decoded
#print axioms fresh
end
end Uniform2752.JoinWords
