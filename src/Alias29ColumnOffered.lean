import Alias29ColumnMiss
import Alias29ColumnRaw
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.Column
noncomputable section
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

variable {J : Type} [DecidableEq J]
theorem addUnique (old more : List J) (h : old.Nodup) : (Top.add old more).Nodup := by
  induction more generalizing old with
  | nil => exact h
  | cons i l ih =>
    change (Top.add (if i ∈ old then old else old ++ [i]) l).Nodup
    apply ih
    split
    · exact h
    next e => simp [List.nodup_append,h]; intro a ha eq;exact e (eq ▸ ha)

theorem retained (side : Top.Side J) (seen : List J) (nd : seen.Nodup)
    (eq : J → J → Bool) (i : J) (hi : i ∈ side.candidates seen.length)
    (self : eq i i = true) (uniq : ∀ j ∈ Top.complete side seen, eq i j = true → j = i) :
    i ∈ Top.batch side eq seen := by
  let m := Top.complete side seen
  have h : (m.filter (eq i)).Nodup := (addUnique seen _ nd).filter _
  have hx : i ∈ m.filter (eq i) := List.mem_filter.mpr ⟨Top.lookup_exists side seen hi,self⟩
  have len : (m.filter (eq i)).length = 1 := by
    rw [←List.toFinset_card_of_nodup h]
    apply Finset.card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    rw [List.mem_toFinset,Finset.mem_singleton]
    exact ⟨fun e => uniq j (List.mem_filter.mp e).1 (List.mem_filter.mp e).2,
      fun e => e.symm ▸ hx⟩
  exact List.mem_filter.mpr ⟨hi,beq_iff_eq.mpr len⟩

structure Access (s : Shp) (o : Orc Node Ans s × (Inp Node s → Ans))
    (side : Top.Side J) (seen : List J) (z : J → Ans) where
  index : Inp Node s → J
  nd : seen.Nodup
  listed : ∀ i ∈ sel merkleNodeOf rsd s o.1, index i ∈ side.candidates seen.length ∧ z (index i) = o.2 i
  found : ∀ j ∈ Top.complete side seen, ∃ a ∈ exl merkleNodeOf rsd s o.1, index a = j ∧ z j = o.2 a

theorem Access.read {s : Shp} {o : Orc Node Ans s × (Inp Node s → Ans)}
    {side : Top.Side J} {seen : List J} {z : J → Ans} (h : Access s o side seen z)
    (x : Node) (hx : x ∈ luv merkleNodeOf rsd s o) :
    ∃ j ∈ Top.batch side (view (map decode z)).equal seen,
      ((view (map decode z)).low j).val = x.toNat % 524288 := by
  obtain ⟨i,hi,rfl,u⟩ := (mem_luv merkleNodeOf rsd s o x).mp hx
  obtain ⟨li,ri⟩ := h.listed i hi
  refine ⟨h.index i,retained side seen h.nd _ _ li (decide_eq_true rfl) ?_,?_⟩
  · intro j hj he
    obtain ⟨a,ha,ia,ra⟩ := h.found j hj
    have same : decode (z (h.index i)) = decode (z j) := of_decide_eq_true he
    have m := congrArg number same
    rw [Short2755.Primary.RootGame.Alias29.Column.num,Short2755.Primary.RootGame.Alias29.Column.num,ri,ra] at m
    have eq : a = i := by
      by_contra ne
      exact u a (List.mem_toFinset.mpr ha) ne (BitVec.eq_of_toNat_eq m.symm)
    exact ia.symm.trans (congrArg h.index eq)
  · change (merkleNodeOf (z (h.index i))).toNat % 524288 = _
    rw [ri]
#print axioms Access.read
end
end Alias29.Shortage
