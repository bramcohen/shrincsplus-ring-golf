import Uniform2752LargeFirstReadBill

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false


set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

section
abbrev RowData (k : Fin 3) (q h : ℕ) (t : Timeline) (c : Change) (L F G : Type) :=
  ((Fin q → Donor.Tape45 (Event.width k)) × L × (Fin h → Fin q) ×
    ((z : Fin 11) → Naming q t c z)) × (F → Fin q) × (G ↪ Fin q)

abbrev Observations (G F : Type) (h : ℕ) := G ⊕ F ⊕ Fin h

variable {q h : ℕ} {L F G N : Type}
  (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket) (S : Finset (Fin q))
  (c : Change) (x : p.History k t c) (fallback : Fin q)
  (labels : L → Fin 11 → Option (Fin q)) (point : Observations G F h → Interval)
  (date : N → ℕ) (near : L → N → Fin q)

def readRows : p.Reads k t r S c x (RowData k q h t c L F G) (Observations G F h) N where
  fallback := fallback
  tape i := i.1.1
  labels i := labels i.1.2.1
  naming i := i.1.2.2.2
  point := point
  obs z i := Sum.elim (fun j => i.2.2 j) (Sum.elim i.2.1 i.1.2.2.1) z
  date := date
  near n i := near i.1.2.1 n

local notation "rows" => p.readRows k t r S c x fallback labels point date near

variable (D : Finset (RowData k q h t c L F G))

theorem recover_rows
    (unique : ∀ i ∈ D, ∀ j ∈ D, i.2.2 = j.2.2 → i.1.2.1 = j.1.2.1)
    (i : RowData k q h t c L F G) (hi : i ∈ D)
    (j : RowData k q h t c L F G) (hj : j ∈ D)
    (tapes : (rows).tape i = (rows).tape j)
    (same : ∀ a, (rows).pick a i = (rows).pick a j) : i = j := by
  have marks : i.2.2 = j.2.2 := by
    apply Function.Embedding.ext
    intro z
    exact same (.inl (.inl z))
  refine Prod.ext (Prod.ext tapes (Prod.ext (unique i hi j hj marks) (Prod.ext ?_ ?_)))
    (Prod.ext ?_ marks)
  · exact funext fun z => same (.inl (.inr (.inr z)))
  · exact extra_inj t c (funext fun z => same (.inr (.inl (.inr (.inl z)))))
  exact funext fun z => same (.inl (.inr (.inl z)))

def firstGroup (G F : Type) (h : ℕ) [Fintype G] [DecidableEq G] [DecidableEq F] :
    Finset (Observations G F h) := univ.image Sum.inl

theorem first_inj [Fintype G] [DecidableEq G] [DecidableEq F] (i : RowData k q h t c L F G) :
    Set.InjOn (fun z => (rows).obs z i) ↑(firstGroup G F h) := by
  intro a ha b hb eq
  obtain ⟨y,_,rfl⟩ := mem_image.mp ha
  obtain ⟨z,_,rfl⟩ := mem_image.mp hb
  exact congrArg Sum.inl (i.2.2.injective eq)
end

variable {q : ℕ} (k : Fin 3) (r : Ticket) (v : Fin q → Donor.Tape45 (Event.width k))

theorem initial_site (l : Fin q) : ((paths45 k v l).site 0).val = (v l).1.val := rfl

theorem initial_set (S : Finset (Fin q)) (same : ∀ l, (v l).1 = Event.owner k r ↔ l ∈ S) :
    actualSet k r v 0 = S := by
  ext l
  rw [← same,actualSet,mem_filter,and_iff_right (mem_univ _)]
  change (paths45 k v l).site 0 = (Event.path k r).site 0 ↔ _
  rw [Fin.ext_iff,initial_site,Fin.ext_iff]
  rfl

theorem far_time (l : Fin q) (s : ℕ)
    (far : Donor.distant (Event.path k r) s ((paths45 k v l).site s).val) : 0 < s := by
  by_contra! le
  have eq : s = 0 := by omega
  subst s
  obtain ⟨z,lo,hi,hit⟩ := far
  rw [initial_site] at hit
  have width := (Event.limits k).2
  have target : ((Event.path k r).site 0).val = (Event.owner k r).val := rfl
  omega

theorem extra_far (s : ℕ) : Donor.distant (Event.path k r) s (Rank.arrivalSite (Event.path k r) s) := by
  refine ⟨1024+((Event.path k r).dir s).toNat,?_,?_,?_⟩
  · omega
  · cases (Event.path k r).dir s <;> decide
  simp [Rank.arrivalSite,Nat.add_assoc]

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
