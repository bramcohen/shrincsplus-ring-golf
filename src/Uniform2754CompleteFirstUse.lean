import Uniform2754ChainRepairPhysicalDiscount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.FirstUse
open PhysicalRanks Paired Wide.Repair.Hybrid

/-- Price per unit of marker mass, with the outward bit already charged. -/
def tariff (t age spent s : ℕ) (l : Lane) : ℚ :=
  if l = .none then 1 else if l = .a ∨ l = .centered then 0 else
    1 / 2 ^ min 11 (max (t+age) (earliest s l) - (t+spent))

variable {i j h d t age spent : ℕ} {z : ℤ}

theorem nonneg (l : Lane) : 0 ≤ tariff t age spent s l := by
  unfold tariff
  split_ifs <;> positivity

theorem separation (m : markAt a w i j z) (small : j ≤ 8)
    (other : z = size j → d ≠ i+1+j) (event : laterSite a w i d) :
    i+1+(if z=0 then 9 else 10) ≤ d := by
  suffices i+1+9 ≤ d ∧ (d=i+1+9 → z=0) by split <;> omega
  rcases event with ⟨lo,e⟩|⟨k,r,y,lo,rfl,u,e⟩|⟨rfl,e⟩
  · rw [show d=i+1+(d-(i+1)) by omega] at e
    rcases returnAlias m small e with ⟨q,b⟩|⟨q,b⟩
    · exact (other b (by omega)).elim
    exact ⟨by omega,fun _ => b (by omega)⟩
  · rw [show k=i+1+(k-(i+1)) by omega] at e
    obtain ⟨x,l,v,r'⟩ := nestedCone e u
    have c := coexist (a:=a) (i:=i+1) m.2.2 r'
    rcases laterMarker small m.1 m.2.1 l v c with ⟨q,b,_⟩|⟨q,b⟩
    · exact (other b (by omega)).elim
    exact ⟨by omega,fun _ => b (by omega)⟩
  exact ⟨by omega,by omega⟩

theorem outward (m : markAt a w i j z) (eq : z = size j)
    (bit : a.dir (i+1+j) = (frame w i).turnBit false) :
    (frame w i).atSite (j+1) (a.site (i+1+(j+1))) (2*size j-1) := by
  subst z
  have e := (frame w i).stepSite (y:=a.site (i+1+j)) m.2.2 false
  rw [←Nat.add_assoc,a.follows (i+1+j),bit]
  simp only [FrameOf.atSite,Geometry.same,Bool.toNat_false,Nat.cast_zero] at e ⊢
  omega

theorem cold (m : markAt a w i j z) (small : j ≤ 8)
    (bit : z = size j → a.dir (i+1+j) = (frame w i).turnBit false)
    (early : h ≤ 9) : a.site (i+1+h) ≠ w.site (i+1+h) := by
  intro same
  obtain ⟨lt,eq⟩ := returnCenter m (by omega) early same
  obtain ⟨y,l,u,r⟩ := positionCone w i h
  rw [←same] at r
  have q := fromPath (a:=a) (i:=i+1) (outward m eq (bit eq)) r (by omega)
  have e : j+(h-(j+1)+1)=h := by omega
  apply outwardNever (j:=j) rfl q (by omega)
  rw [e]
  exact ⟨y,l,u,rfl⟩

/-- A dormant owner restarts on the sibling side of the boundary. -/
def dormant (a w : Contacts.Path) (i : ℕ) :=
  (frame w i).atSite 0 (a.site (i+1)) 0

theorem leftCone (start : dormant a w i)
    (e : (frame w i).atSite h (a.site (i+1+h)) z) (early : h ≤ 9) :
    z < size h ∨ 2049 ≤ z ∨ z < 0 := by
  obtain ⟨x,l,u,v⟩ := fromPath (a:=a) (i:=i+1) (j:=0) start e (Nat.zero_le _)
  rw [Nat.sub_zero,Int.mul_zero,zero_add] at v
  rw [Nat.sub_zero] at u
  have lim := size_mono early
  change size h ≤ 512 at lim
  unfold Geometry.same at v
  omega

theorem dormantCold (start : dormant a w i) (early : h ≤ 9) :
    a.site (i+1+h) ≠ w.site (i+1+h) := by
  intro eq
  obtain ⟨x,l,u,v⟩ := positionCone w i h
  rw [←eq] at v
  have lim := size_mono early
  change size h ≤ 512 at lim
  have := leftCone start v early
  have := size_pos h
  omega

theorem dormantDelay (start : dormant a w i) (event : laterSite a w i d) :
    i+1+10 ≤ d := by
  have aux {h : ℕ} {x : ℤ} (l : size h ≤ x) (u : x ≤ 2*size h)
      (v : (frame w i).atSite h (a.site (i+1+h)) (1024+x)) : 10 ≤ h := by
    by_contra! bad
    have lim := size_mono (show h ≤ 9 by omega)
    change size h ≤ 512 at lim
    have := leftCone start v (by omega)
    have := size_pos h
    omega
  rcases event with ⟨lo,e⟩|⟨k,r,y,lo,rfl,u,e⟩|⟨rfl,e⟩
  · rw [show d=i+1+(d-(i+1)) by omega] at e
    obtain ⟨x,l,v,q⟩ := alternateCone e
    have := aux l v q
    omega
  · rw [show k=i+1+(k-(i+1)) by omega] at e
    obtain ⟨x,l,v,q⟩ := nestedCone e u
    have := aux l v q
    omega
  exact e

variable {X : Type} {p : X → Contacts.Path} {S V : Finset X} {M : ℚ} {l : Lane}

/-- A single fixed site after the forced directions. The cut may precede this date. -/
structure Entry (p : X → Contacts.Path) (w : Contacts.Path) (S : Finset X)
    (t age spent : ℕ) (M : ℚ) : Prop where
  early : t ≤ 26
  range : 9 ≤ age ∧ age ≤ 10
  paid : spent ≤ age
  mass : Sparse p blank S (t+spent) M
  fixed : ∃ y, ∀ v ∈ S, (p v).site (t+spent) = y
  waitFor : ∀ v ∈ S, ∀ d, laterSite (p v) w (t-1) d → t+age ≤ d
  coldAt : ∀ v ∈ S, ∀ d, t ≤ d → d ≤ t+9 → (p v).site d ≠ w.site d

theorem ordinary (early : i+1 ≤ 26) (small : j ≤ 8) (outer : z < size j)
    (old : Sparse p blank S (i+1+j) M)
    (marks : ∀ v ∈ S, markAt (p v) w i j z) :
    Entry p w S (i+1) (if z=0 then 9 else 10) j M := by
  refine ⟨early,by split <;> omega,by split <;> omega,old,?_,?_,?_⟩
  · rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨w.site 0,by simp⟩
    refine ⟨(p x).site (i+1+j),fun v hv => ?_⟩
    have a := (marks v hv).2.2
    have b := (marks x hx).2.2
    exact FrameOf.siteUnique a b
  · exact fun v hv _ e => separation (marks v hv) small (fun h => (outer.ne h).elim) e
  intro v hv d lo hi
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact cold (marks v hv) small (fun e => (outer.ne e).elim) (by omega)

theorem retired (early : i+1 ≤ 26) (small : j ≤ 8)
    (old : Sparse p blank S (i+1+(j+1)) M)
    (fixed : ∃ y, ∀ v ∈ S, (p v).site (i+1+(j+1)) = y)
    (starts : ∀ v ∈ S, dormant (p v) w i) :
    Entry p w S (i+1) 10 (j+1) M := by
  refine ⟨early,by omega,by omega,old,fixed,fun v hv _ e => dormantDelay (starts v hv) e,?_⟩
  intro v hv d lo hi
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact dormantCold (starts v hv) (by omega)

theorem rate (lo : n ≤ d) (hi : d ≤ 44) :
    siteRate d ≤ 1/(2:ℚ)^min 11 n := by
  have a : ∀ i : Fin 45,siteRate i.val ≤ 1/(2:ℚ)^min 11 i.val := by decide +kernel
  apply (a ⟨d,by omega⟩).trans
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (min_le_min_left _ lo))

theorem Entry.point (e : Entry p w S t age spent M)
    (use : l ≠ .a) (idle : l ≠ .centered) (active : l ≠ .none)
    (lane : earliest s l ≤ d) (last : d ≤ 44) (sub : V ⊆ S)
    {y : Site} (hit : ∀ v ∈ V, (p v).site d = y)
    (later : ∀ v ∈ V, laterSite (p v) w (t-1) d ∨ d=44) :
    Sparse p blank V d (M * tariff t age spent s l) := by
  rcases V.eq_empty_or_nonempty with rfl|⟨v,hv⟩
  · intro U h _
    rw [Finset.subset_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (sparseNonneg p e.mass) (nonneg _)
  have h : t+age ≤ d := (later v hv).elim (e.waitFor v (sub hv) d)
    (fun eq => by have := e.early;have := e.range;omega)
  obtain ⟨x,hx⟩ := e.fixed
  have := e.paid
  have pin := Partial.pin e.mass sub (by omega : t+spent ≤ d) last
    (fun v hv => hx v (sub hv)) hit
  apply sparseMono p pin (Subset.refl _)
  rw [tariff,if_neg active,if_neg (not_or.mpr ⟨use,idle⟩)]
  exact mul_le_mul_of_nonneg_left (rate (by omega) (by omega)) (sparseNonneg p e.mass)

theorem Entry.noEarly (e : Entry p w S t age spent M) {v : X} (hv : v ∈ S)
    (cut : s ≤ t+3) (first : d ≤ s+4) (event : laterSite (p v) w (t-1) d) :
    False := by
  have := e.waitFor v hv d event
  have := e.range
  omega

theorem Entry.noEarlyTicket (e : Entry p w S t age spent M) {v : X} (hv : v ∈ S)
    (lo : t ≤ s) (hi : s ≤ t+3) {u : Visit} (block : u.block=s)
    (m : u.holds (p v) w) (now : u.now) (pos : 0 < t) : False := by
  obtain ⟨j,_,r,z,sz,hz⟩ := Visit.stamp m
  apply e.noEarly hv hi (d:=u.date+1+j)
  · unfold Visit.now at now
    unfold Visit.date
    omega
  exact Or.inr (Or.inl ⟨u.date,j,z,by unfold Visit.date;omega,rfl,sz,hz⟩)

#print axioms ordinary
#print axioms retired
#print axioms Entry.point
#print axioms Entry.noEarlyTicket

end Coins.Account.FirstUse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
