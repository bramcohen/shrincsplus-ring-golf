import Uniform2754HighSourceOrbitFirstAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
abbrev Spot := ℕ × ℤ
def slotsHere (g : ℤ) (h : ℕ) : Finset Spot :=
  (range h).biUnion fun i => (Icc 0 (g*size i)).image fun x => (i,x)

theorem slotsMem (z : Spot) : z ∈ slotsHere g h ↔ z.1 < h ∧ 0 ≤ z.2 ∧ z.2 ≤ g*size z.1 := by
  rcases z with ⟨i,x⟩
  simp [slotsHere]

def occupied (f : FrameOf) (p : Tapes (Fin n)) (t h : ℕ) (g : ℤ) :=
  (slotsHere g h).filter (fun z => ∃ a, Many.marker f p t g z.1 z.2 a)

def slotInterval (g : ℤ) (h : ℕ) (z : Spot) :=
  Ico (max 0 ((2*z.2-1)*size (h-z.1-1))) (min (g*size h) ((2*z.2+1)*size (h-z.1-1)))

def slotWeight (g : ℤ) (h : ℕ) (z : Spot) :=
  (if z.2=0 ∨ z.2=g*size z.1 then 1 else 2) * (size (h-z.1-1)).toNat

theorem slotBound {z : Spot} (m : z ∈ slotsHere g h) :
    (slotInterval g h z).card ≤ slotWeight g h z := by
  obtain ⟨hi,a,b⟩ := (slotsMem z).mp m
  have e : g*size h = 2*(g*size z.1)*size (h-z.1-1) := by
    have k := splitSize z.1 (h-z.1-1)
    rw [show z.1+(h-z.1-1+1)=h by omega] at k
    rw [k];ring
  have pos := size_pos (h-z.1-1)
  rw [slotInterval,Int.card_Ico,slotWeight,add_mul,sub_mul,one_mul]
  by_cases eq : z.2=0
  · rw [if_pos (Or.inl eq),eq]
    simp only [mul_zero,zero_mul];omega
  by_cases last : z.2=g*size z.1
  · rw [if_pos (Or.inr last),last];omega
  rw [if_neg (not_or.mpr ⟨eq,last⟩)];omega

theorem slotArea : (g*size h).toNat ≤ (unpaid f p t h g).card +
    ∑ z∈occupied f p t h g, slotWeight g h z := by
  have sub : Ico 0 (g*size h) ⊆ unpaid f p t h g ∪
      (occupied f p t h g).biUnion (slotInterval g h) := by
    intro y hy
    by_cases u : Many.blocked f p t g h y
    · obtain ⟨i,hi,x,a,m,l,r⟩ := u
      have k : (i,x) ∈ occupied f p t h g :=
        mem_filter.mpr ⟨(slotsMem _).mpr ⟨hi,m.1,m.2.1⟩,a,m⟩
      obtain ⟨yl,yr⟩ := mem_Ico.mp hy
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,k,mem_Ico.mpr
        ⟨max_le yl l,lt_min yr r⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hy,u⟩)
  have b := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun z hz => slotBound (mem_filter.mp hz).1)) _))
  simpa [occupied] using b

theorem assignSlots (hg : 0 < g) (small : g*size h ≤ 1024) :
    ∃ a : ↥(occupied f p t h g) ↪ Fin n, ∀ z, Many.marker f p t g z.val.1 z.val.2 (a z) := by
  have get (z : ↥(occupied f p t h g)) : ∃ a, Many.marker f p t g z.val.1 z.val.2 a :=
    (mem_filter.mp z.property).2
  choose a mark using get
  have lt (z : ↥(occupied f p t h g)) := ((slotsMem _).mp (mem_filter.mp z.property).1).1
  refine ⟨⟨a,?_⟩,mark⟩
  intro z y same
  have u := mark z
  rw [same] at u
  obtain ⟨r,s⟩ := Many.one u (mark y) hg small (lt z) (lt y)
  exact Subtype.ext (Prod.ext r s)
#print axioms slotArea
#print axioms assignSlots
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def need (n t h : ℕ) (g : ℤ) : ℕ :=
  (g*size h).toNat-Wave.residual n (firstU n) t h (g*size h).toNat

def Survives (f : FrameOf) (p : Tapes (Fin n)) (t h : ℕ) (g : ℤ) : Prop :=
  ∃ s ⊆ slotsHere g h, need n t h g ≤ ∑ z∈s, slotWeight g h z ∧
    ∃ a : ↥s ↪ Fin n, ∀ z, Many.marker f p t g z.val.1 z.val.2 (a z)

theorem constrained (lo : 29 ≤ n) (hi : n ≤ 73) (l : 12 ≤ t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024) :
    Survives f p t h g := by
  refine ⟨occupied f p t h g,filter_subset _ _,?_,assignSlots hg sites⟩
  have a := slotArea (f:=f) (p:=p) (t:=t) (h:=h) (g:=g)
  have b := unpaidFirst (allBooks n lo hi) lo (by omega) l r hg time sites
  unfold need
  omega

theorem subFrame {y : ℤ} {xs ys : List (Mark (Fin n))}
    (s : Split f p t y g xs ys) (o w : ℤ) (a : 0 ≤ o) (b : 0 < w) (c : o+w ≤ g) :
    ∃ v : FrameOf, v.reverse=f.reverse ∧ f.atSite 11 v.site (y+o) ∧
      Many.roots v p (t+11) (46-(t+11)) w := by
  obtain ⟨x,e,_,_⟩ := s.needs (y+o) (by omega) (by omega)
  refine ⟨⟨x,f.reverse⟩,rfl,e,?_⟩
  intro z l u
  obtain ⟨x',k,j,r⟩ := s.needs (y+o+z) (by omega) (by omega)
  rw [show 46-(t+11)=46-t-11 by omega]
  exact ⟨x',Many.origin f e k,j,r⟩

def subQuote (n t : ℕ) (g : ℤ) (f : FrameOf) (p : Tapes (Fin n)) (y : ℤ) :=
  ∀ o w : ℤ, 0 ≤ o → 0 < w → o+w ≤ g →
  ∃ v : FrameOf, v.reverse=f.reverse ∧ f.atSite 11 v.site (y+o) ∧
    ∀ h, t+11+h ≤ 46 → w*size h ≤ 1024 →
      Survives v p (t+11) h w ∧
      Many.Packed v p (t+11) h w (min (gapLimit n (t+11+h):ℤ) (w*size h))

theorem physical {j : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}
    (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) (e : partialAt j 11 k n a r) :
    let f := firstFrame k r j
    let p := Event.tapes k a
    ∃ y g xs ys, Split f p (j+1) y g xs ys ∧ xs.length + ys.length ≤ n+2 ∧
      g ≤ gapLimit n (j+1+11) ∧ subQuote n (j+1) g f p y := by
  have gap : gapAt j k n a r := by
    unfold gapAt
    rw [min_eq_left (by omega : 11 ≤ 45-j)]
    exact e
  obtain ⟨_,y,g,xs,ys,s⟩ := selectGap k gap
  obtain ⟨v,_,_,roots⟩ := subFrame s 0 g le_rfl s.pos (by omega)
  refine ⟨y,g,xs,ys,s,by simpa using s.length,
    rootLimit lo (by omega) (by omega) (Or.inl hi) (by omega) roots,?_⟩
  intro o w ol wl ow
  obtain ⟨z,rev,x,m⟩ := subFrame s o w ol wl ow
  refine ⟨z,rev,x,?_⟩
  intro h time small
  exact ⟨constrained lo hi (by omega) m wl time small,
    forest lo (by omega) (by omega) (Or.inl hi) m wl h time small⟩
#print axioms physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
