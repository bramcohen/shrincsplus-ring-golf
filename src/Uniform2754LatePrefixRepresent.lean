import Uniform2754LatePrefixChild

/-! Only realized choices need child frames. Keep one representative
for each occurrence in the list and charge it at most once. -/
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

variable {l r : List (Fin n)}

variable {A B : Type}

def oneRep (R : A → B → Prop) (a : A) : List B :=
  if h : ∃ b, R a b then [h.choose] else []

theorem rep_spec {R : A → B → Prop} {a : A} {b : B} (m : b ∈ oneRep R a) : R a b := by
  unfold oneRep at m
  split at m
  · rename_i h
    obtain rfl := List.mem_singleton.mp m
    exact h.choose_spec
  · contradiction

theorem rep_exists {R : A → B → Prop} {a : A} {b : B} (m : R a b) :
    ∃ c ∈ oneRep R a, R a c := by
  have h : ∃ b, R a b := ⟨b,m⟩
  rw [oneRep,dif_pos h]
  exact ⟨_,List.mem_singleton_self _,h.choose_spec⟩

theorem reps_le (R : A → B → Prop) (L : List A) (g : A → ℚ) (f : B → ℚ)
    (nn : ∀ a, 0 ≤ g a) (bound : ∀ a b, R a b → f b ≤ g a) :
    ((L.flatMap (oneRep R)).map f).sum ≤ (L.map g).sum := by
  rw [sum_bind]
  apply List.sum_le_sum
  intro a _
  unfold oneRep
  split
  · rename_i h
    simpa only [List.map_singleton,List.sum_singleton] using bound a _ h.choose_spec
  · simpa using nn a

def realized (k : Fin 3) (q : Tariff n j) (t : ℕ) (u : Frame n j) (a : Choice n)
    (w : Sample n j) := w.hit q t u ∧ w.pick k t = a

def offered (k : Fin 3) (t : ℕ) (u : Frame n j) (w : Sample n j) :=
  physicalChoices (previous w.x t) (rowFor k n j) t (resetAt k t u)
    (busy k w.x w.y w.tr t) (observed k w.x w.y w.tr t) (active k w.x w.y w.tr t)

theorem offered_mem (z : Stable k q t u μ p D) (hw : w.hit q t u) (hv : v.hit q t u)
    (h : Legal k v.x v.y v.tr) (le : t ≤ j) : v.pick k t ∈ offered k t u w := by
  have e := z.same _ _ hw hv
  have a := z.localFacts w hw
  have b := z.localFacts v hv
  rw [offered,e.busy_eq hw hv,e.dates,e.center,←a.fixed.last _ hv.2.1]
  exact picked_mem b.core h (b.resting hv) le

#print axioms offered_mem
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
