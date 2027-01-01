import HeavySlots2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


variable {r : Row} {s : State} {i t : ℕ} {v : Move}

theorem fits_idle (h : Counts r s) (last : t = r.last → i = s.center)
    (serves : Bool) (next w : ℕ) (lower : i ≤ next) (upper : next ≤ s.busy)
    (mem : v ∈ (if t == r.last || serves || s.center != 0 then
      [Move.mk next false 0 s.pending
        (if t == r.last || (!serves && i == s.center) then .old else .skip)
        w (s.center+2) false] else [])) : FitsMove r s i v := by
  split at mem
  · obtain rfl := List.mem_singleton.mp mem
    have hb := h.busy
    have hn := h.count
    split
    · next test =>
        have e : i = s.center := by
          simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at test
          exact test.elim last And.right
        constructor <;> simp <;> omega
    · constructor <;> simp <;> omega
  · simp at mem

theorem fits_moves (h : Counts r s) (le : i ≤ s.center) (last : t = r.last → i = s.center)
    (base mode : ℕ) (hm : mode < if s.pending then 3 else 1)
    (mem : v ∈ moves r t s i base mode) : FitsMove r s i v := by
  have upper : i + (mode == 2).toNat ≤ s.busy := by
    cases hp : s.pending
    · have m0 : mode = 0 := by simp [hp] at hm; omega
      simpa [State.busy,hp,m0] using le
    · have bound : (mode == 2).toNat ≤ 1 := by cases (mode == 2) <;> decide
      simp only [State.busy,hp,Bool.toNat_true]
      omega
  have lower := Nat.le_add_right i (mode == 2).toNat
  unfold moves at mem
  dsimp only at mem
  split at mem
  · exact fits_idle h last _ _ _ lower upper mem
  · rcases List.mem_append.mp mem with idle|act
    · exact fits_idle h last _ _ _ lower upper idle
    · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp act
      exact fits_activate h t i _ _ a lower upper ha

theorem FitsMove.update (ok : FitsMove r s i v) (m : Marks) (hm : m.active.length ≤ i)
    (bit : ℕ) : (m.update s.center bit v.check).active.length ≤ v.center := by
  have a := ok.marks
  have b := ok.old
  cases e : v.check <;> simp [Marks.update,e] at a b ⊢
  all_goals first | omega | (split <;> simp <;> omega)

theorem FitsMove.target (ok : FitsMove r s i v) (m : Marks) (hm : m.active.length ≤ i) (t : ℕ) :
    Counts r (target r t s m v) := by
  refine ⟨ok.busy,ok.cap,?_⟩
  have h := ok.update m hm (2^(t%4))
  unfold Prefix.target
  dsimp only
  split
  · exact Nat.zero_le _
  · simpa [updated,Marks.sort] using h

#print axioms fits_idle
#print axioms fits_moves
#print axioms FitsMove.update
#print axioms FitsMove.target
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
