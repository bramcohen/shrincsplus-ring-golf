import SignLogUpperPartner2752

/-! See SignLogUpperScan2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
variable {m i : ℕ} {rs : List Rec} {xs : List Label} {F : Frame}

theorem Shows.snoc (a : Shows m rs xs) (r : Rec) (tag : r.tag = color m (valOf r)) :
    Shows m (rs ++ [r]) (xs ++ [valOf r]) := by
  refine ⟨by simp [a.values],?_⟩
  intro j hj
  rw [slot_eq hj]
  by_cases lt : j < rs.length
  · rw [List.getElem_append_left lt,← slot_eq lt]
    exact a.tags j lt
  · simp only [List.length_append,List.length_cons,List.length_nil] at hj
    have e : j = rs.length := by omega
    subst j
    simpa using tag

theorem Shows.link (a : Shows m rs xs) (j : ℕ) (p : Word) :
    Shows m (rs.set j ((slot rs j).linked p)) xs := by
  by_cases lt : j < rs.length
  · rw [slot_eq lt]
    constructor
    · rw [List.map_set,show valOf (rs[j].linked p) = valOf rs[j] from rfl,
        ← List.getElem_map valOf (l := rs) (i := j) (h := by simpa using lt),List.set_getElem_self,a.values]
    · intro k hk
      have bound : k < rs.length := by simpa using hk
      have old := a.tags k bound
      rw [slot_eq bound] at old
      rw [slot_eq hk,List.getElem_set]
      split
      · subst k
        exact old
      · exact old
  · rw [List.set_eq_of_length_le (by omega)]
    exact a

theorem Shows.unique (a : Shows m rs xs) {r : Rec} (fresh : valOf r ∉ xs) :
    value r ∉ rs.map value := by
  intro mem
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp mem
  apply fresh
  rw [← a.values]
  exact List.mem_map.mpr ⟨s,hs,Fin.ext eq⟩

theorem shade_lt (x : Label) (pos : 0 < m) : shade m x < m := Nat.mod_lt _ pos

theorem color_eq (x : Label) (b : ℕ) (lt : b < m) (small : m ≤ 128) :
    (color m x == BitVec.ofNat 32 b) = decide (shade m x = b) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro e
    have bound := shade_lt x (by omega : 0 < m)
    have h := congrArg BitVec.toNat e
    rw [color,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at h
    omega
  · intro e
    rw [color,e]

theorem Shows.bucket (a : Shows m F.recs xs) (b : ℕ) (lt : b < m) (small : m ≤ 128) :
    (tagIdx F b).length = (xs.filter (fun x => decide (shade m x = b))).length := by
  have e := congrArg List.length (a.filter (BitVec.ofNat 32 b))
  rw [List.length_map,picks,← List.range_eq_range'] at e
  have same : tagIdx F b = (List.range F.recs.length).filter
      (fun i => (slot F.recs i).tag == BitVec.ofNat 32 b) := by
    apply List.filter_congr
    intro j _
    apply Bool.eq_iff_iff.mpr
    simp [slot]
  rw [same,e]
  exact congrArg List.length (List.filter_congr (fun x _ => color_eq x b lt small))

theorem Shows.space (a : Shows m F.recs xs) (x : Label) (pos : 0 < m) (small : m ≤ 128)
    (bound : ((xs ++ [x]).filter (fun y => decide (shade m y = shade m x))).length ≤ 256) :
    (tagIdx F (shade m x)).length < 256 := by
  rw [a.bucket _ (shade_lt x pos) small]
  simp [List.filter_append] at bound
  omega

#print axioms Shows.snoc
#print axioms Shows.link
#print axioms Shows.unique
#print axioms shade_lt
#print axioms color_eq
#print axioms Shows.bucket
#print axioms Shows.space
end Alias29.U2752.LogHeap.Logical.Upper
