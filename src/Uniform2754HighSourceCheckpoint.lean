import Uniform2754HighSourceDebts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Debt
open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {n : ℕ} (k : Fin 3) (b : Bucket n) (x : Ticket) (i : ℕ)

def state : ℕ → Finset Site
  | 0 => ∅
  | t+1 => if i<t then
      advance (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t (state t)
    else ∅

theorem empty {t : ℕ} (a : t ≤ i+1) : state k b x i t=∅ := by
  cases t with
  | zero => rfl
  | succ j => rw [state,if_neg (by omega)]

def rest (t : ℕ) := (∀ d, i<d → t≤d → d<44 → Event.valid k b x d) ∧
   Guard (Event.terminal k ∘ b) (Event.terminal k x)

theorem shift {t : ℕ} (a : t<44) :
    paid (Event.tapes k b) t (state k b x i t) ∧ rest k b x i t ↔
    paid (Event.tapes k b) (t+1) (state k b x i (t+1)) ∧ rest k b x i (t+1) := by
  rw [state]
  by_cases s : i<t
  · rw [if_pos s]
    have m (r : rest k b x i (t+1)) :=
      advance_iff (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) a
        (joinedSuffix (Event.tapes k b) (Event.path k x)
          (a:=Event.last ∘ b) (b:=Event.last x) (u:=Event.digits ∘ b) (v:=Event.digits x)
          (i:=t+1) (by omega) r.2 (fun d l u => r.1 d (by omega) l u)) (state k b x i t)
    constructor
    · rintro ⟨h,r⟩
      have e : rest k b x i (t+1) := ⟨fun d l j u => r.1 d l (by omega) u,r.2⟩
      exact ⟨(m e).mp ⟨h,r.1 t s le_rfl a⟩,e⟩
    · rintro ⟨h,r⟩
      obtain ⟨e,f⟩ := (m r).mpr h
      refine ⟨e,?_,r.2⟩
      intro d l j u
      by_cases q : d=t
      · subst d;exact f
      exact r.1 d l (by omega) u
  · rw [if_neg s,empty k b x i (by omega : t ≤ i+1)]
    simp only [paid,notMem_empty,false_implies,forall_const,true_and]
    unfold rest
    exact and_congr_left fun _ => ⟨fun h d l j u => h d l (by omega) u,
      fun h d l j u => h d l (by omega) u⟩

theorem splitAt (t : ℕ) (a : t≤44) : suffix k n x i b ↔
    paid (Event.tapes k b) t (state k b x i t) ∧ rest k b x i t := by
  induction t with
  | zero => simp [state,paid,rest,suffix]
  | succ t ih => exact (ih (by omega)).trans (shift k b x i (by omega))

theorem lastTen (s : i<36) : suffix k n x i b ↔
    (∀ y ∈ state k b x i 36, Contacts.Joined (Event.tapes k b) 10 36 y) ∧
    (∀ d, 36≤d → d<44 → Event.valid k b x d) ∧
      Guard (Event.terminal k ∘ b) (Event.terminal k x) := by
  rw [splitAt k b x i 36 (by decide)]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun h d l u => h d (by omega) l u, fun h d _ l u => h d l u⟩
#print axioms lastTen
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Debt
