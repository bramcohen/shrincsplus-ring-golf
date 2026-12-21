import Uniform2754LatePrefixSample
import Uniform2754LatePrefixTerminal

/-! Establish both endpoints of the induction on product frames. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {o : Fin (Event.width k)} {S : Finset (Fin n)}

theorem first_active (hw : w.hit q 0 (Frame.first k o S)) :
    active k w.x w.y w.tr 0 = S := by
  have parent : Event.owner k w.x = o := hw.2.1
  have hy : history (ownerLane k (fixedOwner k o) S) w.y := hw.2.2.1
  rw [←ownerExact] at hy
  rw [active_zero,parent,←fixed_eq k o]
  exact hy

theorem zero_site {a b : Ticket} (e : Event.owner k a = Event.owner k b) :
    (Event.path k a).site 0 = (Event.path k b).site 0 :=
  by
    have h := congrArg Fin.val e
    exact Fin.ext h

theorem first_facts (hw : w.hit q 0 (Frame.first k o S)) :
    LocalFacts k 0 (Frame.first k o S) (fun _ => 0) 1 ∅ w := by
  have parent : Event.owner k w.x = o := hw.2.1
  have act := first_active hw
  have busyEq : busy k w.x w.y w.tr 0 = S := by simp [busy,act,waiting_zero]
  refine ⟨?_,signals_zero _ _ rfl _ _,Discounts.none _ _ _ _,⟨?_,?_,?_⟩,?_,?_⟩
  · have core := core_start k w.x w.y w.tr
    rw [act] at core
    exact core
  · intro v hv
    exact zero_site ((show Event.owner k v = o from hv).trans parent.symm)
  · intro v hv
    rfl
  · intro i hi v hv
    rw [busyEq] at hi
    have same (a : Ticket) (ha : (Frame.first (j:=j) k o S).H i a) :
        Event.owner k a = o := by
      simpa [Frame.first,ownerLane,hi,fixed_eq] using ha
    exact zero_site ((same v hv).trans (same _ (hw.2.2.1 i)).symm)
  · intro i off
    rw [busyEq] at off
    have time : observed k w.x w.y w.tr 0 i = 0 := rfl
    simp only [owed,time,true_or,or_true,if_true]
    apply Dormant.virgin
    funext a
    simp [Frame.first,ownerLane,off,parent,fixed_eq]
  · simp [Frame.first,owed,observed,lastObs_zero]

theorem valid_first (k : Fin 3) (q : Tariff n j) (o : Fin (Event.width k)) (S : Finset (Fin n)) :
    validFrame k q 0 (Frame.first k o S) := by
  refine ⟨zero_le_one,fun _ => 0,1,∅,?_,?_,zero_le_one,fun _ => first_facts,?_⟩
  · intro a ha m v b hv
    change Event.owner k (Wide.replace v a b) = o
    apply Fin.ext
    simp only [Event.owner,Wide.owner]
    exact congrArg Fin.val (show Event.owner k v = o from hv)
  · intro i a ha m v b hv
    have eq : Event.owner k (Wide.replace v a b) = Event.owner k v := by
      apply Fin.ext
      simp only [Event.owner,Wide.owner]
    simpa only [Frame.first,ownerLane,eq] using hv
  · intro w v hw hv
    exact ⟨(first_active hw).trans (first_active hv).symm,rfl⟩

theorem valid_done (lo : 12 ≤ j) (P : Profile)
    (ok : validFrame k (tariff k P) (j+1) u) (a : Ticket) (b : Fin n → Ticket)
    (ha : u.P a) (hb : history u.H b) :
    tariff k P u.prefixTrace a b ≤ u.factor * terminal (rowFor k n j) P.recent P.high P.mid u.state := by
  by_cases pos : 0 < tariff k P u.prefixTrace a b
  · obtain ⟨_,μ,p,D,z⟩ := ok
    have facts := z.localFacts ⟨a,b,u.prefixTrace⟩ ⟨pos,ha,hb,fun _ _ => rfl⟩
    rw [facts.paid]
    exact terminal_price lo P facts.core facts.flags facts.disc pos
  · exact le_trans (le_of_not_gt pos) (mul_nonneg ok.1 (by unfold terminal; split <;> norm_num))

#print axioms valid_first
#print axioms valid_done
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
