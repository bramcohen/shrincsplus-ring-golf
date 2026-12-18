import Uniform2754ChainLateProofDated
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000

def available (k : Fin 3) (r t : ℕ) (H : Ticket → Prop) := r ≤ t ∧ Exposed k r H

theorem releasedPoint (k : Fin 3) {r t : ℕ} (hi : t≤46) (s : Site)
    (H : Ticket → Prop) (stable : available k r t H) :
    probability (fun x => H x ∧ (Event.path k x).site t=s) ≤
      probability H * ((2:ℚ)^(11-(t-r))/2048) := by
  refine (pointAfter stable.2 stable.1 hi s).trans_eq ?_
  have g : (2:ℚ)^(min 11 (t-r)) * 2^(11-(t-r)) = 2048 := by
    rw [←pow_add,show min 11 (t-r)+(11-(t-r))=11 by omega]
    norm_num
  field_simp
  linear_combination - probability H * g

theorem offMarker (k : Fin 3) {n : ℕ} (i : ℕ) (x : Ticket) (z : Cover.Mark (Fin n))
    (l : 0≤z.x) (u : z.x ≤ size z.i) (ht : i+1+z.i≤46) :
    probability (fun y => Event.owner k y ≠ Event.owner k x ∧ matchesAt k (Event.path k x) i z y) ≤
      probability (fun y => Event.owner k y ≠ Event.owner k x) * (degreeScale k.val (i+1)/2048) := by
  by_cases early : i+1+z.i ≤ 44
  · exact HighSource.offMarker k i x z l u early
  let H := fun y => Event.owner k y ≠ Event.owner k x
  have seen : Exposed k 0 H := by
    intro a _ m y d hy
    unfold H Event.owner at *
    simpa only [Wide.owner] using hy
  have nn : 1 ≤ degreeScale k.val (i+1) := le_max_left ..
  by_cases h : ∃ y, matchesAt k (Event.path k x) i z y
  · obtain ⟨y,m⟩ := h
    have b := pointAfter seen (Nat.zero_le _) ht ((Event.path k y).site (i+1+z.i))
    refine (probMono (Q:=fun a => H a ∧ (Event.path k a).site (i+1+z.i)=(Event.path k y).site (i+1+z.i))
      (fun _ t => ⟨t.1,samePoint t.2 m⟩)).trans (b.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (probNN _)
    rw [show min 11 (i+1+z.i-0)=11 by omega]
    norm_num
    linarith
  apply le_trans _ (mul_nonneg (probNN _) (div_nonneg (by linarith : 0 ≤ degreeScale k.val (i+1)) (by norm_num : (0:ℚ)≤2048)))
  simp [probability,Masks.ind,not_exists.mp h,avg]

section


variable (k : Fin 3) {n i : ℕ} {w : Path} {p : Tapes (Fin n)}
    {height : ℕ} {xs : List (Cover.Mark (Fin n))}

theorem assigned (e : Cover.Complete (siblingFrame w i) p (i+1) height xs) (hh : height≤11)
    (s : Finset (Fin n)) (z : Fin n → Cover.Mark (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ)
    (inner : Fin n) (H : Fin n → Ticket → Prop)
    (marks : ∀ a ∈ s, z a ∈ xs ∧ (z a).key=a)
    (valid : ∀ a ∈ s, 1≤r a ∧ r a ≤ i+1 ∧ -4≤d a ∧ d a≤4)
    (site : ∀ a ∈ s, (releaseFrame w i (r a)).atSite 0 (p.pos a (r a)) (d a))
    (unique : ∀ a ∈ s, r a=i+1 → d a=1 → a=inner)
    (bounds : ∀ a ∈ s, i+1+(z a).i≤46)
    (stable : ∀ a ∈ s, available k (r a) (i+1+(z a).i) (H a)) :
    probability (fun b : Bucket n => history H b ∧ ∀ a ∈ s, matchesAt k w i (z a) (b a)) ≤
      probability (history H) * (((∏ a ∈ s, dated (i+1) (r a) (d a) : ℕ) : ℚ) *
        (if 11≤xs.length then 2 else 1) / 2048^s.card) := by
  let P := fun a => matchesAt k w i (z a)
  let raw := fun a => (2:ℚ)^(11-(i+1-r a+(z a).i))/2048
  have hit (a : Fin n) (ha : a∈s) :
      probability (fun x => H a x ∧ P a x) ≤ probability (H a) * raw a := by
    have hm := (Cover.Band.Trail.after _ e _ (marks a ha).1).1.2.2.2
    have le := (valid a ha).2.1
    have m := releasedPoint k (r:=r a) (bounds a ha)
      (p.pos (z a).key (i+1+(z a).i)) (H a) (stable a ha)
    rw [show i+1+(z a).i-r a=i+1-r a+(z a).i by omega] at m
    exact le_trans (probMono (fun _ h => ⟨h.1,samePoint h.2 hm⟩)) m
  refine le_trans ?_ ((historyHit s s (Subset.refl _) H P raw hit).trans ?_)
  · apply probMono
    exact fun b h => ⟨h.1, fun a ha => mem_filter.mpr ⟨ha,h.2 a ha⟩⟩
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  simp only [raw,prod_div_distrib,prod_const]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have g := datedOnce e hh s z r d inner marks valid site unique
  exact_mod_cast g

end

variable (k : Fin 3) {n i : ℕ}
theorem offAssignments (i : ℕ) (x : Ticket) (s : Finset (Fin n))
    (z : Fin n → Cover.Mark (Fin n)) (H : Fin n → Ticket → Prop)
    (untouched : ∀ a ∈ s, H a = (fun y => Event.owner k y ≠ Event.owner k x))
    (valid : ∀ a ∈ s, 0≤(z a).x ∧ (z a).x ≤ size (z a).i ∧ i+1+(z a).i ≤46) :
    probability (fun b : Bucket n => history H b ∧
      ∀ a ∈ s, matchesAt k (Event.path k x) i (z a) (b a)) ≤
      probability (history H) * (degreeScale k.val (i+1)/2048)^s.card := by
  let P := fun a => matchesAt k (Event.path k x) i (z a)
  let q := degreeScale k.val (i+1)/2048
  have each (a : Fin n) (ha : a∈s) :
      probability (fun y => H a y ∧ P a y) ≤ probability (H a) * q := by
    rw [untouched a ha]
    obtain ⟨l,u,h⟩ := valid a ha
    exact offMarker k i x (z a) l u h
  have g := historyHit s s (Subset.refl _) H P (fun _ => q) each
  rw [prod_const] at g
  refine le_trans ?_ g
  apply probMono
  exact fun b h => ⟨h.1, fun a ha => mem_filter.mpr ⟨ha,h.2 a ha⟩⟩

theorem centeredMarker (x : Ticket) (z : Cover.Mark (Fin n))
    (l : 0≤z.x) (u : z.x ≤ size z.i) (ht : i+1+z.i≤46)
    (H : Ticket → Prop)
    (center : ∀ y, H y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1))
    (stable : available k (i+1) (i+1+z.i) H) :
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


theorem centerAssignments (x : Ticket) (s : Finset (Fin n))
    (z : Fin n → Cover.Mark (Fin n)) (H : Fin n → Ticket → Prop)
    (center : ∀ a ∈ s, ∀ y, H a y → (Event.path k y).site (i+1)=(Event.path k x).site (i+1))
    (valid : ∀ a ∈ s, 0≤(z a).x ∧ (z a).x ≤ size (z a).i ∧ i+1+(z a).i ≤46)
    (stable : ∀ a ∈ s, available k (i+1) (i+1+(z a).i) (H a)) :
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
