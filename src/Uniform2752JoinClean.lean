import Uniform2752JoinAll
import Uniform2752JoinPairs

/-! Specialize the outside-view replay to the two match orders. In the
absence of a distinct-packet clash both lists of every producer have
distinct full values. Across the two passes, equal values identify the
same packet and hence the same reusable entry. -/

namespace Uniform2752.JoinClean
open Uniform2752.JoinPackets Uniform2752.JoinProducer Uniform2752.JoinReplay
open Uniform2752.JoinHeap Uniform2752.JoinRows Uniform2752.JoinAll
open Uniform2752.Trees
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Value := Fin (2^128)

def node (x : Value) : Node :=
  let p := (finProdFinEquiv (m := 2^64) (n := 2^64)).symm x
  (BitVec.ofFin p.2, BitVec.ofFin p.1)

theorem node_inj : Function.Injective node := by
  intro x y e
  refine (finProdFinEquiv (m := 2^64) (n := 2^64)).symm.injective (a₁ := x) (a₂ := y) ?_
  exact Prod.ext (congrArg (fun z : Node => z.2.toFin) e)
    (congrArg (fun z : Node => z.1.toFin) e)

def pack (x y : Value) := pair (node x) (node y)

theorem pack_inj (x y u v : Value) (e : pack x y = pack u v) : x = u ∧ y = v := by
  let p : Producer := ⟨2,0,0,0,0⟩
  have pairEq := ordered (p := p) (q := p) (x := node x) (y := node y)
    (u := node u) (v := node v) (congrArg (packet p) e)
  exact ⟨node_inj pairEq.1,node_inj pairEq.2⟩

/-- All joins immediately above tips have modulus one. -/
def agree (m : ℕ) (x y : Value) : Bool :=
  decide (x.val % 2^120 % m = y.val % 2^120 % m)

def combine (m : ℕ) (L R : Runs Value) : Runs Body :=
  ⟨JoinPairs.payloads L.first R.first (agree m) pack false,
   JoinPairs.payloads L.batch R.batch (agree m) pack true⟩

variable (T : Tree) (f : Tree.Prepare) (g : G)

def bits (k : ℕ) := if T.doubled ∧ leaves T.layer ≤ k then 119 else 120

def decode (k : ℕ) (x : BitVec 256) : Value :=
  ⟨JoinSplit.value (bits T k) x, by
    rw [← JoinSplit.limb_read]
    apply Nat.lt_of_lt_of_le (Fin.isLt _)
    unfold bits
    split <;> decide⟩

abbrev scan := T.rules f (decode T) combine

def Clear (j : ℕ) (s : Shape) : Prop :=
  let r := (scan T f).run g j s
  ∀ x ∈ r.both, ∀ y ∈ r.both, (scan T f).read g j x = (scan T f).read g j y → x = y

theorem clear_child (r : Row) (safe : ¬ bad T f (decode T) combine r g)
    (j : ℕ) (s : Shape) (side : Bool)
    (pos : j = if side then 2*r.j+1 else 2*r.j)
    (sub : s = if side then r.right else r.left) :
    Clear T f g j s := by
  have mem (b : Body) (h : b ∈ ((scan T f).run g j s).both) :
      (side,b) ∈ (scan T f).calls g r.j r.left r.right := by
    subst j s
    cases side
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨b,h,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨b,h,rfl⟩)
  have widthEq : bits T j = width T r := by
    have eq := siblings T.layer r.j
    have jle : leaves T.layer ≤ j ↔ leaves T.layer ≤ 2*r.j := by
      split at pos <;> omega
    simp only [bits,width,jle]
  intro x hx y hy e
  by_contra ne
  apply safe
  refine ⟨(side,x),mem x hx,(side,y),mem y hy,?_,?_⟩
  · exact fun h => ne (fields h).2
  · have a := congrArg Fin.val e.symm
    change JoinSplit.value (bits T j) (g (packet (T.producer j) y)) =
      JoinSplit.value (bits T j) (g (packet (T.producer j) x)) at a
    rw [widthEq,pos] at a
    exact a

def ValidTips : Shape → Prop
  | .leaf n => n ≤ 8
  | .join _ _ _ a b => ValidTips a ∧ ValidTips b

def Unique (j : ℕ) (s : Shape) : Prop :=
  let r := ((scan T f).run g j s).map ((scan T f).read g j)
  r.first.Nodup ∧ r.batch.Nodup

private theorem lift {j : ℕ} {s : Shape} (clear : Clear T f g j s) (A B : List Body)
      (eq : (scan T f).run g j s = ⟨A,B⟩) (ha : A.Nodup) (hb : B.Nodup) :
      Unique T f g j s := by
    unfold Clear at clear
    unfold Unique
    rw [eq] at clear ⊢
    exact ⟨(List.nodup_map_iff_inj_on ha).mpr (fun x hx y hy =>
      clear _ (List.mem_append_left _ hx) _ (List.mem_append_left _ hy)),
      (List.nodup_map_iff_inj_on hb).mpr (fun x hx y hy =>
      clear _ (List.mem_append_right _ hx) _ (List.mem_append_right _ hy))⟩

theorem unique (j : ℕ) (s : Shape) (tips : ValidTips s)
    (safe : ∀ r ∈ rows j s, ¬ bad T f (decode T) combine r g)
    (clear : Clear T f g j s) : Unique T f g j s := by
  induction s generalizing j with
  | leaf n =>
    have h : ((List.range n).map (T.tip f g j)).Nodup := by
      apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
      intro a ha b hb e
      have hn (i : ℕ) : (T.tip f g j i).1.val = i % 8 := by
        unfold Tree.tip
        dsimp only
        split <;> rfl
      have same := congrArg (fun z : Body => z.1.val) e
      rw [hn,hn,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (List.mem_range.mp ha) tips),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (List.mem_range.mp hb) tips)] at same
      exact same
    exact lift T f g clear _ _ (by rw [Rules.run]; rfl) h h
  | join m n c a b left right =>
    rw [rows] at safe
    have yes := safe _ List.mem_cons_self
    have L := left (2*j) tips.1 (fun r hr =>
      safe r (List.mem_cons_of_mem _ (List.mem_append_left _ hr)))
      (clear_child T f g _ yes _ _ false rfl rfl)
    have R := right (2*j+1) tips.2 (fun r hr =>
      safe r (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
      (clear_child T f g _ yes _ _ true rfl rfl)
    exact lift T f g clear _ _ (by rw [Rules.run]; rfl)
      ((JoinPairs.distinct _ _ (agree m) pack false L.1 R.1 pack_inj).sublist
        (List.take_sublist _ _))
      ((JoinPairs.distinct _ _ (agree m) pack true L.2 R.2 pack_inj).sublist
        (List.take_sublist _ _))

#print axioms pack_inj
#print axioms clear_child
#print axioms unique
def NoTwins : ℕ → Shape → Prop
  | _, .leaf _ => True
  | j, .join _ _ _ a b =>
    (Clear T f g (2*j) a ∧ Unique T f g (2*j) a) ∧
    (Clear T f g (2*j+1) b ∧ Unique T f g (2*j+1) b) ∧
    NoTwins (2*j) a ∧ NoTwins (2*j+1) b

theorem clean (j : ℕ) (s : Shape) (tips : ValidTips s)
    (safe : ∀ r ∈ rows j s, ¬ bad T f (decode T) combine r g) :
    NoTwins T f g j s := by
  induction s generalizing j with
  | leaf => exact True.intro
  | join m n c a b left right =>
    rw [rows] at safe
    have yes := safe _ List.mem_cons_self
    have hl := clear_child T f g _ yes _ _ false rfl rfl
    have hr := clear_child T f g _ yes _ _ true rfl rfl
    have sl : ∀ r ∈ rows (2*j) a, ¬ bad T f (decode T) combine r g :=
      fun r e => safe r (List.mem_cons_of_mem _ (List.mem_append_left _ e))
    have sr : ∀ r ∈ rows (2*j+1) b, ¬ bad T f (decode T) combine r g :=
      fun r e => safe r (List.mem_cons_of_mem _ (List.mem_append_right _ e))
    rw [NoTwins]
    exact ⟨⟨hl, unique T f g _ _ tips.1 sl hl⟩, ⟨hr, unique T f g _ _ tips.2 sr hr⟩,
      left _ tips.1 sl, right _ tips.2 sr⟩

private def checkTips : Shape → Bool
  | .leaf n => decide (n ≤ 8)
  | .join _ _ _ a b => checkTips a && checkTips b

private theorem checked (s : Shape) : checkTips s = true → ValidTips s := by
  induction s with
  | leaf => simp [checkTips, ValidTips]
  | join _ _ _ _ _ l r =>
    simp only [checkTips, ValidTips, Bool.and_eq_true]
    exact fun h => ⟨l h.1,r h.2⟩

theorem covered (e : ¬ NoTwins T f g 1 (layout T.layer)) :
    other T f (decode T) combine g := by
  have tips : ∀ t, checkTips (layout t) = true := by decide +kernel
  by_contra h
  exact e (clean T f g _ _ (checked _ (tips T.layer)) (fun r hr b => h ⟨r,hr,b⟩))

open ShrincsGolfCandidate.Match in
theorem twin_le [Fintype X] [Fintype PacketWord] [Fintype JoinSplit.Answer] :
    pr (fun u => ¬ NoTwins T f u 1 (layout T.layer)) ≤ 1 / 2^86 :=
  (pr_mono (covered T f)).trans (JoinAll.other_le T f (decode T) combine)

#print axioms covered
#print axioms twin_le
end
end Uniform2752.JoinClean
