import Uniform2754HighSourceExposure
import Alias29CoverAlias
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
section
section
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
structure Stop where
  time : ℕ
  site : Site
  out : Option Bool
  resume : ℕ

namespace Stop
def valid (s : Stop) (r : ℕ) := r ≤ s.time ∧
  s.time + (if s.out.isSome then 1 else 0) ≤ s.resume ∧ s.resume≤46
def price (s : Stop) (r : ℕ) : ℚ :=
  (1/2^min 11 (s.time-r)) * (if s.out.isSome then 1/2 else 1)
def keep (s : Stop) (k : Fin 3) (H : Ticket → Prop) (x : Ticket) :=
  (H x ∧ (Event.path k x).site s.time=s.site) ∧ ∀ d, s.out=some d → Event.turn x s.time=d

theorem nonneg (s : Stop) (r : ℕ) : 0 ≤ s.price r := by unfold price;split <;> positivity

theorem applyStop {k : Fin 3} {r : ℕ} {H : Ticket → Prop} {s : Stop}
    (h : Exposed k r H) (ok : s.valid r) :
    Exposed k s.resume (s.keep k H) ∧ probability (s.keep k H) ≤ probability H * s.price r := by
  obtain ⟨t,y,_|b,u⟩ := s <;> simp only [valid,Option.isSome_none,Option.isSome_some,
    Bool.false_eq_true,if_false,if_true] at ok
  · have eq : keep ⟨t,y,none,u⟩ k H = (fun x => H x ∧ (Event.path k x).site t=y) := by
      funext x; simp [keep]
    rw [eq]
    refine ⟨((h.later ok.1).both (exposedSite k (by omega) y)).later (show t≤u by omega),?_⟩
    simpa [price] using pointAfter h ok.1 (by omega) y
  have eq : keep ⟨t,y,some b,u⟩ k H =
      (fun x => (H x ∧ (Event.path k x).site t=y) ∧ Event.turn x t=b) := by
    funext x;simp [keep]
  rw [eq]
  have e := (h.later ok.1).both (exposedSite k (by omega) y)
  have z := bitAfter e (by omega) y (fun _ p => p.2) b
  refine ⟨((e.later (Nat.le_succ t)).both (exposedDir k (by omega) b)).later (show t+1≤u by omega),?_⟩
  simpa [price,mul_assoc] using z.trans (mul_le_mul_of_nonneg_right
    (pointAfter h ok.1 (by omega) y) (by norm_num : (0:ℚ)≤1/2))
end Stop

def legal : ℕ → List Stop → Prop
  | _, [] => True
  | r, s::ss => s.valid r ∧ legal s.resume ss

def chainPrice : ℕ → List Stop → ℚ
  | _, [] => 1
  | r, s::ss => s.price r * chainPrice s.resume ss

def chain (k : Fin 3) : (Ticket → Prop) → List Stop → Ticket → Prop
  | H, [] => H
  | H, s::ss => chain k (s.keep k H) ss

theorem chainNN (r : ℕ) (ss : List Stop) : 0 ≤ chainPrice r ss := by
  induction ss generalizing r with
  | nil => simp [chainPrice]
  | cons s ss ih => exact mul_nonneg (s.nonneg r) (ih s.resume)

theorem repeated {k : Fin 3} {r : ℕ} {H : Ticket → Prop} (ss : List Stop)
    (h : Exposed k r H) (ok : legal r ss) :
    probability (chain k H ss) ≤ probability H * chainPrice r ss := by
  induction ss generalizing r H with
  | nil => simp [chain,chainPrice]
  | cons s ss ih =>
    obtain ⟨e,cost⟩ := Stop.applyStop h (s:=s) ok.1
    rw [chain,chainPrice,←mul_assoc]
    exact (ih e ok.2).trans (mul_le_mul_of_nonneg_right cost (chainNN _ _))
#print axioms repeated
end

open Contacts Batch Finset PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
variable {H : Type} [DecidableEq H] {xs : List (Cover.Mark H)} {f : FrameOf} {p : Tapes H} {t h : ℕ}

def owners (xs : List (Cover.Mark H)) := xs.toFinset.image Cover.Mark.key

def firstOf (xs : List (Cover.Mark H)) (a : H) (z : Cover.Mark H) :=
  z ∈ xs ∧ z.key=a ∧ ∀ y ∈ xs, y.key=a → z.i ≤ y.i

theorem pick (xs : List (Cover.Mark H)) (a : H) (ha : a∈owners xs) :
    ∃ z, firstOf xs a z := by
  obtain ⟨y,hy,ky⟩ := mem_image.mp ha
  let L := xs.toFinset.filter (fun z => z.key=a)
  have hh : L.Nonempty := ⟨y,mem_filter.mpr ⟨hy,ky⟩⟩
  obtain ⟨z,hz,sm⟩ := exists_min_image L Cover.Mark.i hh
  obtain ⟨m,e⟩ := mem_filter.mp hz
  exact ⟨z,List.mem_toFinset.mp m,e,fun y g b =>
    sm y (mem_filter.mpr ⟨List.mem_toFinset.mpr g,b⟩)⟩

def heads (xs : List (Cover.Mark H)) (a : H) :=
  if u : a∈owners xs then (pick xs a u).choose else ⟨0,0,a⟩

theorem headSpec (a : H) (ha : a∈owners xs) : firstOf xs a (heads xs a) := by
  rw [heads,dif_pos ha]
  exact (pick xs a ha).choose_spec

theorem owns {z : Cover.Mark H} (m : z∈xs) : z.key∈owners xs :=
  mem_image.mpr ⟨z,List.mem_toFinset.mpr m,rfl⟩

def returns (xs : List (Cover.Mark H)) (a : H) :=
  ∃ z ∈ xs, z.key=a ∧ (heads xs a).i < z.i

theorem atMostTwo (e : Cover.Complete f p t h xs) (hh : h≤11)
    (a : H) (ha : a∈owners xs) (m : Cover.Mark H) (hm : m ∈ xs) (key : m.key=a) :
    m=heads xs a ∨
      (returns xs a ∧ m.i=10 ∧ ((heads xs a).x=0 ∨ (heads xs a).x=size (heads xs a).i)) := by
  obtain ⟨inH,kh,sm⟩ := headSpec a ha
  have a₁ := (Cover.Band.Trail.after _ e _ inH).1.2
  have b := (Cover.Band.Trail.after _ e _ hm).1
  have hi : m.i<h := b.1
  have b₁ := b.2
  rw [key] at b₁
  rw [kh] at a₁
  rcases (sm m hm key).eq_or_lt with q|q
  · rw [q] at a₁
    have u := Cover.sameTime a₁ b₁ (by omega)
    left
    have eqMark (z w : Cover.Mark H) (i : z.i=w.i) (x : z.x=w.x) (k : z.key=w.key) : z=w := by
      cases z;cases w;simp_all
    exact eqMark _ _ q.symm u.symm (key.trans kh.symm)
  exact Or.inr ⟨⟨m,hm,key,q⟩,Cover.reuse a₁ b₁ q (by omega)⟩

theorem returnInfo (e : Cover.Complete f p t h xs) (hh : h≤11) (a : H) (u : returns xs a) :
    (heads xs a).i < 10 ∧ h=11 ∧ 12≤xs.length ∧
      ((heads xs a).x=0 ∨ (heads xs a).x=size (heads xs a).i) := by
  obtain ⟨m,hm,key,q⟩ := u
  have ha := owns hm
  rw [key] at ha
  rcases atMostTwo e hh a ha m hm key with d|⟨_,late,side⟩
  · rw [d] at q;omega
  have hi : m.i<h := (Cover.Band.Trail.after _ e _ hm).1.1
  have cost := Cover.levels e hh m hm
  exact ⟨by omega,by omega,by omega,side⟩
#print axioms returnInfo
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
