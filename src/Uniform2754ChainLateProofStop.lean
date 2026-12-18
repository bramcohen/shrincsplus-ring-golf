import Uniform2754ChainLateProofLogged
import Uniform2754ChainLateProofCoarse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {b : Bucket n} {i : Fin n}

def together (k : Fin 3) (x y : Ticket) (t : ℕ) :=
  (Event.path k y).site t = (Event.path k x).site t

theorem noLast (h : prior k j x b) (same : together k x (b i) j) :
    together k x (b i) (j+1) := by
  have eq : (Event.path k (b i)).dir j = (Event.path k x).dir j := by
    by_contra ne
    have z : (Event.path k (b i)).dir j = !((Event.path k x).dir j) := by
      revert ne
      cases (Event.path k (b i)).dir j <;> cases (Event.path k x).dir j <;> decide
    apply h.2.1
    left
    refine ⟨i,?_⟩
    change (Event.path k (b i)).site (j+1) = Sibling (Event.path k x) j
    rw [Path.follows,z,show (Event.path k (b i)).site j = _ from same]
    rfl
  unfold together at *
  rw [Path.follows,Path.follows,eq,same]

theorem resumeCenter (h : prior k j x b) {l : ℕ} (le : l ≤ j+1)
    (same : together k x (b i) l) :
    together k x (b i) (j+1) ∨
    ∃ t, l ≤ t ∧ t < j ∧ (∀ u, l ≤ u → u ≤ t → together k x (b i) u) ∧
      ¬together k x (b i) (t+1) := by
  by_cases last : together k x (b i) (j+1)
  · exact .inl last
  have bad : ∃ u, l ≤ u ∧ ¬together k x (b i) u := ⟨j+1,le,last⟩
  have spec := Nat.find_spec bad
  have up := Nat.find_min' bad (show l ≤ j+1 ∧ ¬together k x (b i) (j+1) from ⟨le,last⟩)
  have diff : Nat.find bad ≠ l := by
    intro e
    rw [e] at spec
    exact spec.2 same
  let t := Nat.find bad - 1
  have e : Nat.find bad = t+1 := by unfold t; omega
  have before (u : ℕ) (hu : l ≤ u) (ut : u ≤ t) : together k x (b i) u := by
    by_contra z
    have := Nat.find_min' bad ⟨hu,z⟩
    omega
  rw [e] at spec
  refine .inr ⟨t,by omega,?_,before,spec.2⟩
  by_contra ge
  exact last (noLast h (before j (by omega) (by omega)))

def releasedAt (k : Fin 3) (x : Ticket) (j : ℕ) (b : Bucket n)
    (owner i : Fin n) (r : ℕ) (d : ℤ) :=
  1 ≤ r ∧ r ≤ j+1 ∧ -4 ≤ d ∧ d ≤ 4 ∧ ¬together k x (b i) r ∧
    (releaseFrame (Event.path k x) j r).atSite 0 ((Event.path k (b i)).site r) d ∧
    (r=j+1 → d=1 → i=owner)

theorem lastLog (h : prior k j x b) {a : Schedule n j}
    (ok : ∀ t, selected k x b t.val (a t)) (fallback i : Fin n) :
    let owner := selectedInner a (Event.path k x) fallback
    (Event.owner k (b i) ≠ Event.owner k x ∧ ∀ r, ¬Logged a i r) ∨
      together k x (b i) (j+1) ∨
      ∃ r d, releasedAt k x j b owner i r d ∧ ∀ t, Logged a i t → t ≤ r := by
  let L := (range (j+2)).filter (Logged a i)
  have mem (t : ℕ) (g : Logged a i t) : t ∈ L :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le g.valid.2),g⟩
  have resume (l : ℕ) (lo : l ≤ j+1) (s : together k x (b i) l)
      (latest : ∀ t, Logged a i t → t ≤ l) :
      together k x (b i) (j+1) ∨
      ∃ r d, releasedAt k x j b (selectedInner a (Event.path k x) fallback) i r d ∧
        ∀ t, Logged a i t → t ≤ r := by
    rcases resumeCenter h lo s with e | ⟨t,lt,tj,prev,neq⟩
    · exact .inl e
    obtain ⟨z,hz⟩ := nearDeparture k x (b i) j t (prev t lt le_rfl) neq
    refine .inr ⟨t+1,_,⟨by omega,by omega,?_,?_,neq,hz,by omega⟩,fun u g => ?_⟩
    · split <;> decide
    · split <;> decide
    · exact (latest u g).trans (by omega)
  by_cases ne : L.Nonempty
  · let r := L.max' ne
    have hit : Logged a i r := (mem_filter.mp (L.max'_mem ne)).2
    have after := fun t g => le_max' L t (mem t g)
    by_cases s : together k x (b i) r
    · exact .inr (resume r hit.valid.2 s after)
    obtain ⟨d,lo,up,site,unique⟩ := Logged.release ok fallback hit
    exact .inr (.inr ⟨r,d,⟨hit.valid.1,hit.valid.2,lo,up,s,site,unique⟩,after⟩)
  have none (t : ℕ) (g : Logged a i t) : False := ne ⟨t,mem t g⟩
  by_cases eq : Event.owner k (b i) = Event.owner k x
  · have init : together k x (b i) 0 := by
      apply Fin.ext
      change (Event.owner k (b i)).val = (Event.owner k x).val
      rw [eq]
    exact .inr (resume 0 (by omega) init (fun t g => (none t g).elim))
  exact .inl ⟨eq,none⟩
#print axioms lastLog
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
