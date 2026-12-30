import Uniform2752InteriorBandLaneMax
import Uniform2752InteriorBandTransport

/-! See InteriorTransportReuse2752, Linking the packed dot product. -/
namespace Uniform2752InteriorBandLane
open Uniform2754.SideEval.Wide Uniform2752InteriorBandTransport
set_option autoImplicit false
set_option maxHeartbeats 900000

def packed (v : List Nat) := v.foldr (fun a z => a + 2^48*z) 0

def columns : Nat → List (List Nat) → List Nat
  | 0, _ => []
  | m+1, rs => packed (rs.map (·.headD 0)) :: columns m (rs.map (·.tail))

variable {a : List Nat} {rs : List (List Nat)} {m n b : Nat}

theorem packed_vec (hn : a.length ≤ n) :
    packed a = vec 48 n (fun j => a.getD j 0) := by
  induction n generalizing a with
  | zero =>
    have : a = [] := by simpa using hn
    simp [this,packed,vec,Alias29.Radix.encode]
  | succ n ih =>
    rw [head]
    cases a with
    | nil =>
      have e := ih (a := []) (by simp)
      simp [List.getD,packed] at e ⊢
      rw [←e]
    | cons u a =>
      have e := ih (a := a) (by simpa using hn)
      change u + 2^48*packed a = _
      rw [e,add_comm]
      simp [List.getD]

private theorem packed_cons (u : Nat) (a : List Nat) (rs : List (List Nat)) :
    u * packed (rs.map (·.headD 0)) + packed ((rs.map (·.tail)).map (dot a)) =
      packed (rs.map (dot (u::a))) := by
  induction rs with
  | nil => simp [packed]
  | cons r rs ih =>
    have e : dot (u::a) r = u*r.headD 0 + dot a r.tail := by
      cases r <;> simp [dot]
    simp only [List.map_cons,e,packed,List.foldr_cons] at *
    rw [←ih]
    ring

theorem dot_columns (ha : a.length ≤ m) (rs : List (List Nat)) :
    dot a (columns m rs) = packed (rs.map (dot a)) := by
  induction a generalizing m rs with
  | nil =>
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      change 0 = 0 + 2^48 * packed (rs.map (dot []))
      rw [←ih]
      rfl
  | cons u a ih =>
    cases m with
    | zero => simp at ha
    | succ m =>
      rw [columns,dot,ih (by simpa using ha),packed_cons]

theorem maxdot_iff : maxdot rs a ≤ b ↔ ∀ r ∈ rs, dot a r ≤ b := by
  constructor
  · exact fun le r hr => (le_maxdot a hr).trans le
  intro h
  unfold maxdot
  suffices ∀ c ≤ b, rs.foldl (fun m r => max m (dot a r)) c ≤ b from this 0 (Nat.zero_le _)
  induction rs with
  | nil => exact fun c hc => hc
  | cons r rs ih =>
    rw [List.forall_mem_cons] at h
    exact fun c hc => ih h.2 _ (max_le hc h.1)

theorem score_le (ha : ∀ u ∈ a, u < 2^32) (r : List Nat) :
    dot a r ≤ 2^32*r.sum := by
  induction a generalizing r with
  | nil => exact Nat.zero_le _
  | cons u a ih =>
    rw [List.forall_mem_cons] at ha
    cases r with
    | nil => exact Nat.zero_le _
    | cons v r =>
      rw [dot,List.sum_cons,mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ha.1.le) (ih ha.2 _)

theorem get_le_iff (hn : a.length ≤ n) :
    (∀ i < n, a.getD i 0 ≤ b) ↔ ∀ u ∈ a, u ≤ b := by
  constructor
  · intro h u hu
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hu
    simpa [List.getD,hi] using h i (hi.trans_le hn)
  · intro h i _
    by_cases hi : i < a.length
    · simpa [List.getD,hi] using h _ (List.getElem_mem hi)
    simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

def best (k : Nat) (cols a : List Nat) :=
  digit 48 0 (reduce 47 1 k (dot a cols))

theorem best_eq {k : Nat} (length : rs.length ≤ 2^k)
    (small : ∀ r ∈ rs, r.sum ≤ 4040) (ha : a.length ≤ m) (ok : ∀ u ∈ a, u < 2^32) :
    best k (columns m rs) a = maxdot rs a := by
  have len : (rs.map (dot a)).length ≤ 1*2^k := by simpa using length
  have bound : ∀ j < 1*2^k, (rs.map (dot a)).getD j 0 < 2^47 := by
    have h : ∀ u ∈ rs.map (dot a), u ≤ 2^47-1 := by
      intro u hu
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
      exact (score_le ok r).trans ((Nat.mul_le_mul_left _ (small r hr)).trans (by decide))
    exact fun j hj => Nat.lt_succ_of_le ((get_le_iff len).mpr h j hj)
  suffices h : ∀ b, best k (columns m rs) a ≤ b ↔ maxdot rs a ≤ b from
    le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)
  intro b
  rw [best,dot_columns ha,packed_vec len,reduce_le bound (by decide),maxdot_iff]
  simpa [List.mem_map] using (get_le_iff (b := b) len)

#print axioms best_eq
end Uniform2752InteriorBandLane
