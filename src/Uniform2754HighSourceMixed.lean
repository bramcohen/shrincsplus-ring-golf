import Uniform2754HighSourceMarker
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable (k : Fin 3) {n i : ℕ}

theorem centeredMarker (x : Ticket) (z : Cover.Mark (Fin n))
    (l : 0≤z.x) (u : z.x ≤ size z.i) (ht : i+1+z.i≤44)
    (H : Ticket → Prop)
    (center : ∀ y, H y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1))
    (stable : stableUntil k (i+1) (i+1+z.i) H) :
    probability (fun y => H y ∧ matchesAt k (Event.path k x) i z y) ≤
      probability H * (2/2048) := by
  by_cases h : ∃ y, H y ∧ matchesAt k (Event.path k x) i z y
  · obtain ⟨y,p,m⟩ := h
    have late : 10≤z.i := centerTooLate (p:=Event.tapes k (fun _ : Fin 1 => y)) (u:=0)
      (w:=Event.path k x) (j:=z.i) (x:=z.x) (i:=i) (center y p) ⟨l,u,m⟩
    have bound := releasedPoint k (r:=i+1) ht ((Event.path k y).site (i+1+z.i)) H stable
    refine le_trans (probMono (Q:=fun a => H a ∧
      (Event.path k a).site (i+1+z.i)=(Event.path k y).site (i+1+z.i))
      (fun _ t => ⟨t.1,samePoint t.2 m⟩)) (bound.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (probNN _)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have d := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2)
      (show 11-(i+1+z.i-(i+1))≤1 by omega)
    simpa using d
  apply le_trans _ (mul_nonneg (probNN _) (by norm_num : (0:ℚ)≤2/2048))
  simp [probability,Masks.ind,not_exists.mp h,avg]

def includeHits (H P : Fin n → Ticket → Prop) (s : Finset (Fin n)) (a : Fin n) (y : Ticket) :=
  H a y ∧ (a ∈ s → P a y)

theorem included (H P : Fin n → Ticket → Prop) (s : Finset (Fin n)) :
    history (includeHits H P s) =
      (fun b : Bucket n => history H b ∧ ∀ a ∈ s, P a (b a)) := by
  funext b
  exact propext ⟨fun q => ⟨fun a => (q a).1,fun a => (q a).2⟩,
    fun h a => ⟨h.1 a,h.2 a⟩⟩

theorem unchanged {H P : Fin n → Ticket → Prop} {s : Finset (Fin n)} {a : Fin n} (h : a∉s) :
    includeHits H P s a=H a := by
  funext y
  simp [includeHits,h]

theorem centerAssignments (x : Ticket) (s : Finset (Fin n))
    (z : Fin n → Cover.Mark (Fin n)) (H : Fin n → Ticket → Prop)
    (center : ∀ a ∈ s, ∀ y, H a y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1))
    (valid : ∀ a ∈ s, 0≤(z a).x ∧ (z a).x ≤ size (z a).i ∧ i+1+(z a).i ≤44)
    (stable : ∀ a ∈ s, stableUntil k (i+1) (i+1+(z a).i) (H a)) :
    probability (fun b : Bucket n => history H b ∧
      ∀ a ∈ s, matchesAt k (Event.path k x) i (z a) (b a)) ≤
      probability (history H) * (2/2048)^s.card := by
  let P := fun a => matchesAt k (Event.path k x) i (z a)
  have each (a : Fin n) (ha : a∈s) :
      probability (fun y => H a y ∧ P a y) ≤ probability (H a) * (2/2048) := by
    obtain ⟨l,u,h⟩ := valid a ha
    exact centeredMarker k x (z a) l u h (H a) (center a ha) (stable a ha)
  have g := historyHit s s (Subset.refl _) H P (fun _ => 2/2048) each
  rw [prod_const] at g
  refine le_trans ?_ g
  apply probMono
  exact fun b h => ⟨h.1, fun a ha => mem_filter.mpr ⟨ha,h.2 a ha⟩⟩
#print axioms centerAssignments
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
