import HeavyFirstLength2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

attribute [local irreducible] Finset.univ
set_option maxRecDepth 18000

namespace FirstSource
open Contacts.Sieve Contacts.Sieve.Large Contacts.Sieve.Small FirstCover
open Histories.MarkerTerms

abbrev Price := Fin 3 → ℕ → ℕ → ℕ → Bool → ℕ
variable (P : Price) (k : Fin 3) {q : ℕ} (e j : ℕ) (a : Bucket q) (r : Ticket)

def source (q : ℕ) : Source q where
  gate j a r := (Event.regular k a r ∧ Meeting.blocked k a r j) ∧ Paid.prior k j a r
  charge e j b a r := ∑ xs ∈ family b,
    routePrice (firstFrame k r j) (Event.tapes k a) (j+1) xs
      (length q (P k q e j b) xs) (demand q xs)

theorem gates : Gates (source P k q) k := by
  intro _ _ _ _ g
  exact ⟨⟨g.1.1,g.2⟩,g.1.2⟩

theorem select (b : Bool) :
    Selected (source P k q) k j e b (family b) (length q (P k q e j b)) (demand q) :=
  fun _ _ => rfl

theorem entered (h : deepAt j k q a r) : (source P k q).gate j a r :=
  ⟨⟨h.1,h.2.2.1⟩,h.2.2.2.2⟩

theorem route_nn (xs : List Arc) (n c : ℕ) :
    0 ≤ routePrice (firstFrame k r j) (Event.tapes k a) (j+1) xs n c := by
  have eq := public_sum (firstFrame k r j) (Event.tapes k a) (j+1)
    {xs} (fun _ => n) (fun _ => c)
  rw [sum_singleton] at eq
  rw [eq]
  refine sum_nonneg fun z _ => ?_
  split
  · exact amount_nn _ _
  exact le_rfl

theorem charge_nn (b : Bool) : 0 ≤ (source P k q).charge e j b a r :=
  sum_nonneg fun xs _ => route_nn k j a r xs _ _

theorem covers (lo : 29 ≤ q) (hi : q ≤ 45) (hj : j < 36) (deep : deepAt j k q a r) :
    ∃ b, 1 ≤ (source P k q).charge e j b a r := by
  obtain ⟨xs,hx,_,pay⟩ := deep_route lo hi hj deep
  let b := decide (xs ∈ triples)
  have mem : xs ∈ family b := (member xs b).mpr ⟨hx,rfl⟩
  refine ⟨b,le_trans (pay _ _ (allowed_demand q xs) (length_ok q (P k q e j b) xs)) ?_⟩
  exact single_le_sum (f := fun u => routePrice (firstFrame k r j) (Event.tapes k a)
    (j+1) u (length q (P k q e j b) u) (demand q u))
    (fun u _ => route_nn k j a r u _ _) mem

#print axioms gates
#print axioms select
#print axioms entered
#print axioms route_nn
#print axioms charge_nn
#print axioms covers
end FirstSource
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
