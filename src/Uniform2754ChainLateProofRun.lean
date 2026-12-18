import Uniform2754ChainLateProofPlanCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def runStart (k : Fin 3) (x y : Ticket) (t : ℕ) :=
  ((range t).filter (fun u => ¬together k x y u)).sup Nat.succ

theorem runStart_le (k : Fin 3) (x y : Ticket) (t : ℕ) :
    runStart k x y t ≤ t := by
  apply Finset.sup_le
  intro u hu
  exact mem_range.mp (mem_filter.mp hu).1

theorem runStart_eq {y : Ticket} {t r : ℕ} (le : t ≤ r)
    (same : ∀ u, t ≤ u → u < r → together k x y u) :
    runStart k x y t = runStart k x y r := by
  unfold runStart
  have e : ((range t).filter (fun u => ¬together k x y u)) =
      ((range r).filter (fun u => ¬together k x y u)) := by
    ext u
    simp only [mem_filter,mem_range]
    exact ⟨fun h => ⟨h.1.trans_le le,h.2⟩,
      fun h => ⟨lt_of_not_ge (fun g => h.2 (same u g h.1)),h.2⟩⟩
  rw [e]

theorem runStart_injective {y : Ticket} {r s : ℕ} (hr : r ≤ j+1) (hs : s ≤ j+1)
    (er : r < j+1 → ¬together k x y r) (es : s < j+1 → ¬together k x y s)
    (eq : runStart k x y r = runStart k x y s) : r = s := by
  have step (a b : ℕ) (lt : a < b) (bad : ¬together k x y a) :
      a+1 ≤ runStart k x y b :=
    Finset.le_sup (f:=Nat.succ) (mem_filter.mpr ⟨mem_range.mpr lt,bad⟩)
  rcases lt_trichotomy r s with h|h|h
  · exact (Nat.not_succ_le_self r ((step r s h (er (h.trans_le hs))).trans
      (eq.ge.trans (runStart_le k x y r)))).elim
  · exact h
  · exact (Nat.not_succ_le_self s ((step s r h (es (h.trans_le hr))).trans
      (eq.le.trans (runStart_le k x y s)))).elim

def runKey (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (i : Fin n) :=
  runStart k x (y i) (anchor a i)

variable (k : Fin 3) (hn : 0<n) (hj : j<44) (x : Ticket)
theorem sameRun {H G : Region n} {y : Bucket n}
    (h : H ∈ regions k hn hj x) (g : G ∈ regions k hn hj x)
    (a : H y) (b : G y)
    (eq : runKey k x y (planFor k hn hj x H) = runKey k x y (planFor k hn hj x G)) :
    H = G := by
  apply sameEnds k hn hj x h g a b
  funext i
  obtain ⟨l,r,u,z⟩ := (assignedPlan k hn hj x h a).2.2 i
  obtain ⟨l',r',u',z'⟩ := (assignedPlan k hn hj x g b).2.2 i
  exact runStart_injective r r' z z'
    ((runStart_eq l u).symm.trans ((congrFun eq i).trans (runStart_eq l' u')))

#print axioms sameRun
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
