import Uniform2754ChainLateProofSchedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

inductive Logged (a : Schedule n j) (i : Fin n) : ℕ → Prop
  | single (t : Fin j) (u : Bool) (e : a t = .inl (i,u)) : Logged a i (t.val+1)
  | double (t : Fin j) (p : Bool → Fin n) (z : Bool) (e : a t = .inr p) (own : p z = i) :
      Logged a i (t.val+2)

theorem Logged.valid {a : Schedule n j} {i : Fin n} {r : ℕ} (e : Logged a i r) :
    1 ≤ r ∧ r ≤ j+1 := by cases e <;> omega

theorem Logged.release {b : Bucket n} {a : Schedule n j}
    (ok : ∀ t, selected k x b t.val (a t)) (fallback : Fin n) {i : Fin n} {r : ℕ}
    (e : Logged a i r) :
    ∃ d : ℤ, -4 ≤ d ∧ d ≤ 4 ∧ (releaseFrame (Event.path k x) j r).atSite 0
      ((Event.path k (b i)).site r) d ∧
      (r = j+1 → d = 1 → i = selectedInner a (Event.path k x) fallback) := by
  let w := Event.path k x
  cases e with
  | single t u ha =>
    have h := ok t
    rw [ha,selected] at h
    obtain ⟨lo,up,_⟩ := directCheck (!w.dir j) (w.dir t.val) ((Event.path k (b i)).dir t.val) u
    exact ⟨_,le_trans (by decide : (-4:ℤ) ≤ -2) lo,up.trans (by decide),directSite w (Event.path k (b i)) _ j _ h.1,by omega⟩
  | double t p z ha own =>
    subst i
    have h := ok t
    rw [ha,selected] at h
    have ne : (Event.path k (b (p z))).site (t.val+1) ≠ Sibling w t.val :=
      fun eq => h.1 (.inl ⟨p z,eq⟩)
    let y := Event.path k (b (p z))
    have point := pairSite w y t.val j z ne (h.2 z)
    obtain ⟨lo,up,only⟩ := gapCheck (!w.dir j) (w.dir t.val) z (w.dir (t.val+1)) (y.dir (t.val+1))
    refine ⟨_,lo,up,point,?_⟩
    intro last val
    have eq : t.val+1 = j := by omega
    rw [innerAt a _ fallback t eq p ha]
    apply congrArg p
    apply only
    rw [eq]
    simpa only [eq] using val
#print axioms Logged.release
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
