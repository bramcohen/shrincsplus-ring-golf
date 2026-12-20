import Uniform2754LatePrefixMaskTime
import Uniform2754LatePrefixTests

/-! Propagate both the label masks and the paid rank product through
one physical action. The result is uniform in the future trace. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset RankMask
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {μ : Fin n → ℕ}
variable {K L H : Finset (Fin n)} {t : ℕ} {m : Marks}

def Matches (j t : ℕ) (μ : Fin n → ℕ) (c : Calendar (Fin n)) :=
  t ≤ j → ∀ b : Fin 11, b.val = t/4 → Current c b t μ

def advanceMask (r : Row) (t : ℕ) (H : Finset (Fin n)) (μ : Fin n → ℕ) :=
  if closing r t then (fun _ => 0) else groupMask H μ (t%4)

theorem rank_advance (hj : j < 44) (le : t ≤ j) (s : State) (v : Move)
    (track : Registry K μ m)
    (act : RankAction μ K s.center v.check H L)
    (actual : (calendar k x y tr).helpers t = H)
    (matchAt : Matches j t μ (calendar k x y tr)) :
    let r : Row := ⟨Event.width k,n,j⟩
    let c := calendar k x y tr
    let ν := advanceMask r t H μ
    Registry L ν (target r t s m v).marks ∧ Matches j (t+1) ν c ∧
      accrued c.tests j (t+1) ≤ accrued c.tests j t * multiplier rankPrice r t s m v := by
  let r : Row := ⟨Event.width k,n,j⟩
  have updatedReg : Registry L (groupMask H μ (t%4)) (updated t s m v) :=
    act.record t track
  have current (b : Fin 11) (eq : b.val = t/4) :
      Current (calendar k x y tr) b (t+1) (groupMask H μ (t%4)) := by
    rw [←actual]
    exact (matchAt le b eq).next eq
  refine ⟨?_,?_,rank_step k x y tr hj t le s m v ?_⟩
  · simp only [target,advanceMask]
    split
    · exact Registry.empty _
    · obtain ⟨_,_,proof⟩ := updatedReg
      exact proof.sort
  · intro ht b eq
    unfold advanceMask
    split
    · rename_i h
      simp only [closing,Bool.or_eq_true,beq_iff_eq] at h
      have e : t+1 = 4*b.val := by omega
      rw [e]
      exact current_start _ _
    · rename_i h
      simp only [closing,Bool.or_eq_true,beq_iff_eq] at h
      exact current b (by omega)
  · intro close b eq
    apply (current b eq).compile updatedReg
    intro i z hz
    have bound := (helper_time hz).1
    simp only [closing,Bool.or_eq_true,beq_iff_eq] at close
    unfold date at *
    omega

#print axioms rank_advance
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
