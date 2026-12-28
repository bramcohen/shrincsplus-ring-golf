import Uniform2752JoinClean
import Uniform2752JoinCount
import Uniform2752JoinSelect

/-! At a ready charged site, Reads.short tests the actual pre-cap
recovery length. No conditioning on readiness is used. -/
namespace Uniform2752.JoinReady
open Uniform2752.JoinClean Uniform2752.JoinProducer Uniform2752.JoinPackets
open Uniform2752.JoinReplay Uniform2752.JoinTails Uniform2752.JoinHeap
open Alias29.Contest
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def spare : Fin 10988 ↪ Body where
  toFun i := (0,0, fun _ => BitVec.ofNat 64 i.val)
  inj' a b h := by
    have e := congrArg (fun z : Body => (z.2.2 0).toNat) h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.val < 2^64),
      Nat.mod_eq_of_lt (by omega : b.val < 2^64)] at e
    exact Fin.ext e

variable (T : Tree) (f : Tree.Prepare) (j : T.Site) (a b : Trees.Shape)

def lists (v : Outside (T.reserve j)) (s : Bool) :=
  ((scan T f).run (extend (T.reserve j) v) (T.child j s) (if s then b else a)).batch

theorem lists_eq (g : G) (s : Bool) :
    lists T f j a b (fun x => g x.val) s =
    ((scan T f).run g (T.child j s) (if s then b else a)).batch := by
  have eq := extend_same (T.reserve j) g
  have h := (scan T f).run_congr (T.tip_eq f j _ _ eq) (T.child j s)
    (if s then b else a) (fun k hk d =>
      eq _ (T.below j k (by unfold Tree.child at hk; split at hk <;> omega) d))
  exact congrArg Runs.batch h

variable [Fintype PacketWord]

local instance (priority := high) bodyEq : DecidableEq Body := Classical.typeDecidableEq _

def draw (i : Fin 3) (d : Fin 8) : Reads X i d :=
  JoinSelect.reads i d spare (T.reserve j) (lists T f j a b)

theorem low_eq (g : G) (hi : 2*j.val+1 < leaves T.layer) (s : Bool) (x : Body) :
    ((JoinSelect.pool (T.reserve j)).low g (JoinSelect.side s x)).val =
    ((scan T f).read g (T.child j s) x).val % 2^120 := by
  rw [JoinSelect.low]
  have h : T.child j s < leaves T.layer := by
    unfold Tree.child
    split <;> omega
  change _ = JoinSplit.value (bits T (T.child j s)) (g (T.reserve j (s,x))) % 2^120
  rw [bits, if_neg (by omega), JoinSplit.value, Nat.add_mul_mod_self_right,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_mod]

abbrev values (g : G) (k : ℕ) (s : Trees.Shape) :=
  (((scan T f).run g k s).batch.map ((scan T f).read g k))

def incoming (g : G) (m : ℕ) :=
  JoinPairs.payloads (values T f g (2*j.val) a) (values T f g (2*j.val+1) b)
    (agree m) pack true

theorem test (g : G) (i : Fin 3) (d : Fin 8) (hi : 2*j.val+1 < leaves T.layer)
    (left : Unique T f g (2*j.val) a) (right : Unique T f g (2*j.val+1) b)
    (nl : ((scan T f).run g (2*j.val) a).batch.length = JoinSelect.size i d)
    (nr : ((scan T f).run g (2*j.val+1) b).batch.length = JoinSelect.size i d) :
    (draw T f j a b i d).short g ↔
    (incoming T f j a b g ((moduli i).get d)).length < (widths i).get d.castSucc := by
  let L := ((scan T f).run g (2*j.val) a).batch
  let R := ((scan T f).run g (2*j.val+1) b).batch
  have hl : L.Nodup := List.Nodup.of_map _ left.2
  have hr : R.Nodup := List.Nodup.of_map _ right.2
  have sl : lists T f j a b (fun x => g x.val) false = L := lists_eq T f j a b g false
  have sr : lists T f j a b (fun x => g x.val) true = R := lists_eq T f j a b g true
  unfold draw
  rw [JoinSelect.short_iff _ _ _ _ _ g L R sl sr hl hr nl nr]
  let m := (moduli i).get d
  let res := fun z => (((JoinSelect.pool (T.reserve j)).low g z).val % m)
  have c := JoinCount.count (L.map (JoinSelect.side false)) (R.map (JoinSelect.side true))
    (L.map ((scan T f).read g (2*j.val))) (R.map ((scan T f).read g (2*j.val+1)))
    (agree m) pack res (hl.map (JoinSelect.side false).injective)
    (hr.map (JoinSelect.side true).injective) (by simp) (by simp)
  have e := c (by
    intro x y hx hy
    simp only [agree, List.get_eq_getElem, List.getElem_map, decide_eq_true_eq, res,
      low_eq T f j g hi]
    rfl)
  exact iff_of_eq (congrArg (fun n => n < (widths i).get d.castSucc) e.symm)

#print axioms lists_eq
#print axioms low_eq
#print axioms test
end
end Uniform2752.JoinReady
