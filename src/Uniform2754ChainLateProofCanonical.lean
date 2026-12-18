import Uniform2754ChainLateProofReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {a : Schedule n j} {b : Bucket n}

def anchor (a : Schedule n j) (i : Fin n) :=
  ((range (j+2)).filter (Logged a i)).sup id

theorem anchorSpec (a : Schedule n j) (i : Fin n) :
    (anchor a i = 0 ∨ Logged a i (anchor a i)) ∧
    (∀ t, Logged a i t → t ≤ anchor a i) ∧ anchor a i ≤ j+1 := by
  let T := (range (j+2)).filter (Logged a i)
  have mem (t : ℕ) (h : Logged a i t) : t ∈ T := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le h.valid.2),h⟩
  have up (t : ℕ) (h : Logged a i t) : t ≤ anchor a i := le_sup (f:=id) (mem t h)
  have last : anchor a i ≤ j+1 := by
    change T.sup id ≤ j+1
    apply Finset.sup_le
    intro t ht
    exact (show Logged a i t from (mem_filter.mp ht).2).valid.2
  refine ⟨?_,up,last⟩
  by_cases ne : T.Nonempty
  · have h := (mem_filter.mp (T.max'_mem ne)).2
    have eq : anchor a i = T.max' ne :=
      le_antisymm (Finset.sup_le fun t ht => le_max' T t ht) (up _ h)
    exact .inr (eq.symm ▸ h)
  have e : T = ∅ := not_nonempty_iff_eq_empty.mp ne
  left
  change T.sup id = 0
  rw [e,sup_empty]
  rfl

def stopped (k : Fin 3) (x : Ticket) (a : Schedule n j) (i : Fin n) (y : Ticket) (r : ℕ) :=
  anchor a i ≤ r ∧ r ≤ j+1 ∧
  (∀ t, anchor a i ≤ t → t < r → together k x y t) ∧
  (r < j+1 → ¬together k x y r)

theorem canonical (h : prior k j x b) (ok : ∀ t, selected k x b t.val (a t))
    (fallback i : Fin n) :
    ∃ z : Exit k x b a (selectedInner a (Event.path k x) fallback) i,
      stopped k x a i (b i) z.stopAt := by
  obtain ⟨event,top,up⟩ := anchorSpec a i
  by_cases c : together k x (b i) (anchor a i)
  · by_cases bad : ∃ u, anchor a i ≤ u ∧ u ≤ j+1 ∧ ¬together k x (b i) u
    · set r := Nat.find bad with er
      have spec := Nat.find_spec bad
      rw [← er] at spec
      obtain ⟨lo,hi,diff⟩ := spec
      have lt : anchor a i < r := lt_of_le_of_ne lo (by
        intro e
        exact diff (e ▸ c))
      have pre (t : ℕ) (l : anchor a i ≤ t) (u : t < r) : together k x (b i) t := by
        by_contra w
        exact (Nat.find_min bad u) ⟨l,by omega,w⟩
      have eq : r-1+1=r := by omega
      have prev := pre (r-1) (by omega) (by omega)
      have nz : ¬together k x (b i) (r-1+1) := by rw [eq];exact diff
      have before : r < j+1 := by
        by_contra z
        have e : r-1=j := by omega
        rw [e] at prev nz
        exact nz (noLast h prev)
      obtain ⟨bit,site⟩ := nearDeparture k x (b i) j (r-1) prev nz
      rw [eq] at site
      have g : releasedAt k x j b (selectedInner a (Event.path k x) fallback) i r (if bit then 1 else -1) :=
        ⟨by omega,hi,by split <;> decide,by split <;> decide,diff,site,by omega⟩
      exact ⟨.gone r _ g (fun t w => (top t w).trans lo),lo,hi,pre,fun _ => diff⟩
    · have pre (t : ℕ) (l : anchor a i ≤ t) (u : t ≤ j+1) : together k x (b i) t :=
        Classical.byContradiction fun z => bad ⟨t,l,u,z⟩
      exact ⟨.follow (pre _ up le_rfl),up,le_rfl,fun t l u => pre t l u.le,fun e => (lt_irrefl _ e).elim⟩
  rcases event with eq | hit
  · rw [eq] at c
    have off : Event.owner k (b i) ≠ Event.owner k x := by
      intro e
      apply c
      apply Fin.ext
      change (Event.owner k (b i)).val = (Event.owner k x).val
      rw [e]
    have clear (t : ℕ) (ht : Logged a i t) : False := by
      have := ht.valid.1
      have := top t ht
      omega
    exact ⟨.unused off clear,eq.le,Nat.zero_le _,fun t _ lt => (Nat.not_lt_zero _ lt).elim,fun _ => c⟩
  obtain ⟨d,lo,hi,site,unique⟩ := Logged.release ok fallback hit
  exact ⟨.gone _ d ⟨hit.valid.1,up,lo,hi,c,site,unique⟩ top,
    le_rfl,up,fun _ l u => (l.not_gt u).elim,fun _ => c⟩
theorem stopUnique {a : Schedule n j} {i : Fin n} {y : Ticket} {r t : ℕ}
    (hr : stopped k x a i y r) (ht : stopped k x a i y t) : r = t := by
  obtain ⟨lr,ur,pre,finish⟩ := hr
  obtain ⟨lt,ut,pre',finish'⟩ := ht
  rcases lt_trichotomy r t with h|h|h
  · exact (finish (h.trans_le ut) (pre' r lr h)).elim
  · exact h
  · exact (finish' (h.trans_le ur) (pre t lt h)).elim

theorem stopped.copy {a : Schedule n j} {i : Fin n} {r : ℕ} {u y : Ticket}
    (s : stopped k x a i u r) (pre : frozen k r u y) : stopped k x a i y r := by
  refine ⟨s.1,s.2.1,fun t ht h => ?_,fun h e => ?_⟩
  · exact (pre.1 t h.le).trans (s.2.2.1 t ht h)
  · exact s.2.2.2 h ((pre.1 r le_rfl).symm.trans e)

theorem replayStop {a : Schedule n j} {b : Bucket n} {i own : Fin n} {y : Ticket}
    (z : Exit k x b a own i) (s : stopped k x a i (b i) z.stopAt) (h : z.H y) :
    stopped k x a i y z.stopAt := by
  cases z with
  | follow same => exact s.copy h
  | gone r d ok latest => exact s.copy h
  | unused off clear =>
    refine ⟨s.1,s.2.1,fun t _ ht => (Nat.not_lt_zero _ ht).elim,fun _ e => ?_⟩
    apply h
    apply Fin.ext
    exact congrArg (fun a : Site => a.val) e
#print axioms replayStop
#print axioms canonical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
