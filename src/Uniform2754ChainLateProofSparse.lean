import Uniform2754ChainLateProofRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


theorem runStart_prev {y : Ticket} {t : ℕ} (pos : runStart k x y t ≠ 0) :
    ¬together k x y (runStart k x y t - 1) := by
  let T := (range t).filter (fun u => ¬together k x y u)
  have ne : T.Nonempty := by
    by_contra e
    apply pos
    change T.sup Nat.succ = 0
    rw [not_nonempty_iff_eq_empty.mp e,Finset.sup_empty]
    rfl
  have eq : runStart k x y t = (T.max' ne)+1 := by
    change T.sup Nat.succ = _
    exact le_antisymm (Finset.sup_le fun u hu => Nat.succ_le_succ (le_max' T u hu))
      (Finset.le_sup (f:=Nat.succ) (T.max'_mem ne))
  rw [eq,Nat.add_sub_cancel]
  exact (mem_filter.mp (T.max'_mem ne)).2

def possibleLog (k : Fin 3) (x y : Ticket) (j s : ℕ) : Prop :=
  (∃ t : Fin j, s = t.val+1 ∧ ∃ u, directObservation (Event.path k x) (Event.path k y) t.val u ∧
    (u = false → Event.digits x t.val ≤ Event.digits y t.val)) ∨
  (∃ t : Fin j, s = t.val+2 ∧ (Event.path k y).site (t.val+1) ≠ Sibling (Event.path k x) t.val ∧
    ∃ z, Pair ((Event.path k y).site (t.val+1)) (Alias29.step (Sibling (Event.path k x) t.val) z))

theorem logPossible {a : Schedule n j} {y : Bucket n} {i : Fin n} {s : ℕ}
    (supp : supports k x y a) (e : Logged a i s) : possibleLog k x (y i) j s := by
  cases e with
  | single t u g =>
    have h := supp t
    rw [g] at h
    exact Or.inl ⟨t,rfl,u,h⟩
  | double t p z g own =>
    have h := supp t
    rw [g] at h
    simp only [positiveAt] at h
    subst i
    exact Or.inr ⟨t,rfl,(h z).1,z,(h z).2⟩

def starts (k : Fin 3) (x y : Ticket) (j : ℕ) : Finset ℕ :=
  insert 0 ((range (j+2)).filter fun s => ¬together k x y (s-1) ∧
    (together k x y s ∨ possibleLog k x y j s))

theorem keyMem {a : Schedule n j} {y : Bucket n} (supp : supports k x y a) (i : Fin n) :
    runKey k x y a i ∈ starts k x (y i) j := by
  unfold starts runKey
  rw [mem_insert]
  by_cases z : runStart k x (y i) (anchor a i) = 0
  · exact .inl z
  have le := runStart_le k x (y i) (anchor a i)
  obtain ⟨event,_,last⟩ := anchorSpec a i
  refine .inr (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le.trans last)),
    runStart_prev z,?_⟩)
  rcases le.eq_or_lt with eq | lt
  · right
    rw [eq]
    exact logPossible supp (event.resolve_left (fun h => z (eq.trans h)))
  · left
    by_contra bad
    exact Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ)
      (mem_filter.mpr ⟨mem_range.mpr lt,bad⟩) :
      (runStart k x (y i) (anchor a i))+1 ≤ runStart k x (y i) (anchor a i))

#print axioms keyMem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
