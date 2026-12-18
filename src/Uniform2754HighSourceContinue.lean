import Uniform2754HighSourceChain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable {k : Fin 3} {n i m : ℕ} {x : Ticket} {H : Fin n → Ticket → Prop}
    {rates : Fin n → ℚ} {T : Finset (Fin n)} {A : Bucket n → Prop}

theorem chainIff (k : Fin 3) (H : Ticket → Prop) (ss : List Stop) (x : Ticket) :
    chain k H ss x ↔ H x ∧ ∀ s ∈ ss,
      (Event.path k x).site s.time=s.site ∧ ∀ d, s.out=some d → Event.turn x s.time=d := by
  induction ss generalizing H with
  | nil => simp [chain]
  | cons s ss ih =>
    rw [chain,ih]
    simp only [Stop.keep,List.forall_mem_cons]
    tauto

def meetsStops (k : Fin 3) (ss : List Stop) (x : Ticket) :=
  ∀ s ∈ ss, (Event.path k x).site s.time=s.site ∧ ∀ d, s.out=some d → Event.turn x s.time=d

theorem continued (k : Fin 3) (H : Fin n → Ticket → Prop) (T : Finset (Fin n))
    (r : Fin n → ℕ) (ss : Fin n → List Stop)
    (exposed : ∀ a ∈ T, Exposed k (r a) (H a)) (ok : ∀ a ∈ T, legal (r a) (ss a)) :
    probability (fun b : Bucket n => history H b ∧ ∀ a ∈ T, meetsStops k (ss a) (b a)) ≤
      probability (history H) * ∏ a ∈ T, chainPrice (r a) (ss a) := by
  let P := fun a => meetsStops k (ss a)
  have hit (a : Fin n) (ha : a∈T) : probability (fun y => H a y ∧ P a y) ≤
      probability (H a) * chainPrice (r a) (ss a) := by
    have eq : (fun y => H a y ∧ P a y) = chain k (H a) (ss a) := by
      funext y
      exact propext (chainIff k (H a) (ss a) y).symm
    rw [eq]
    exact repeated _ (exposed a ha) (ok a ha)
  refine le_trans ?_ (historyHit T T (Subset.refl _) H P (fun a => chainPrice (r a) (ss a)) hit)
  apply probMono
  exact fun b h => ⟨h.1, fun a ha => mem_filter.mpr ⟨ha,h.2 a ha⟩⟩

theorem descriptionContinued (v : Description k n i m x H rates T A)
    (ss : Fin n → List Stop)
    (exposed : ∀ a ∈ T, Exposed k (i+1+(v.z a).i) (H a))
    (ok : ∀ a ∈ T, legal (i+1+(v.z a).i) (ss a)) :
    probability (fun b : Bucket n => A b ∧ ∀ a ∈ T, meetsStops k (ss a) (b a)) ≤
      probability (history H) * sizeFactor m *
      (∏ a ∈ T, rates a * (degreeScale k.val (i+1)/2048)) *
      ∏ a ∈ T, chainPrice (i+1+(v.z a).i) (ss a) := by
  let P := fun a => matchesAt k (Event.path k x) i (v.z a)
  let G := includeHits H P T
  let times := fun a => i+1+(v.z a).i
  have sub (b : Bucket n) : A b → history G b := by
    dsimp only [G]
    rw [included]
    exact v.covered b
  let u : Description k n i m x H rates T (history G) :=
    { v with covered := fun b h => by rw [included] at h;exact h }
  have openAfter (a : Fin n) (ha : a∈T) : Exposed k (times a) (G a) := by
    intro t ht w y b e
    refine ⟨exposed a ha t ht w y b e.1,?_⟩
    intro q
    have hh := v.bounds a (v.split ▸ ha)
    have site := exposedSite k (hh.trans (by decide)) ((Event.path k y).site (times a)) t ht w y b rfl
    unfold P matchesAt
    rw [site]
    exact e.2 q
  refine le_trans ?_ ((continued k G T times ss openAfter ok).trans
    (mul_le_mul_of_nonneg_right (descriptionCost u) (prod_nonneg fun _ _ => chainNN _ _)))
  exact probMono (fun b h => ⟨sub b h.1,h.2⟩)
#print axioms descriptionContinued
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
