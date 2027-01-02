import Uniform2754HighSourceFront
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
section
section
section
section
variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
theorem moveSuffix (σ : Equiv.Perm (Fin n)) (b : Bucket n) (e : suffix k n x i b) :
    suffix k n x i (b ∘ σ) := by
  exact ⟨fun t h l => by
    rcases e.1 t h l with z|⟨a,r,f⟩
    · exact Or.inl (Event.joined_mono k b (b ∘ σ) (fun j => ⟨σ.symm j,by simp⟩) _ _ _ z)
    exact Or.inr ⟨σ.symm a,by simpa [Event.tapes] using r,by simpa using f⟩,by
      obtain ⟨⟨a,w⟩,⟨d,z⟩,v⟩ := e.2
      refine ⟨⟨σ.symm a,by simpa using w⟩,⟨σ.symm d,by simpa using z⟩,?_⟩
      rcases v with ⟨c,q⟩|v
      · exact Or.inl ⟨σ.symm c,by simpa using q⟩
      right
      intro c
      obtain ⟨l,r⟩ := v c
      exact ⟨σ.symm l,by simpa using r⟩⟩

theorem moveCost (σ : Equiv.Perm (Fin n)) (H : Box n) :
    tailCost (suffix k n x i) (H ∘ σ) = tailCost (suffix k n x i) H := by
  have u (b : Bucket n) : suffix k n x i (b ∘ σ) ↔ suffix k n x i b :=
    ⟨fun p => by simpa [Function.comp_def] using moveSuffix k x i σ.symm _ p,
      moveSuffix k x i σ b⟩
  have w (b : Bucket n) : history (H ∘ σ) (b ∘ σ) ↔ history H b :=
    ⟨fun p a => by simpa using p (σ.symm a),fun p a => p (σ a)⟩
  unfold tailCost probability avg
  congr 1
  rw [←Equiv.sum_comp (shiftBucket σ)]
  apply sum_congr rfl
  intro b _
  change Masks.ind (history (H ∘ σ) (b ∘ σ) ∧ suffix k n x i (b ∘ σ)) = _
  rw [u,w]
#print axioms moveCost
end

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
def orbit (H : Box n) : Boxes n := univ.image (fun σ : Equiv.Perm (Fin n) => H ∘ σ)

theorem orbitSelf (H : Box n) : H ∈ orbit H :=
  mem_image.mpr ⟨Equiv.refl _,mem_univ _,rfl⟩

theorem orbitEq (H G : Box n) (e : G ∈ orbit H) : orbit G=orbit H := by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp e
  ext J
  constructor
  · intro a
    obtain ⟨τ,_,rfl⟩ := mem_image.mp a
    exact mem_image.mpr ⟨τ.trans σ,mem_univ _,rfl⟩
  intro a
  obtain ⟨τ,_,rfl⟩ := mem_image.mp a
  exact mem_image.mpr ⟨τ.trans σ.symm,mem_univ _,by funext j;simp⟩

def representative (s : Boxes n) : Box n :=
  if h : s.Nonempty then h.choose else fun _ _ => False

theorem representativeCost (H : Box n) :
    tailCost (suffix k n x i) (representative (orbit H)) = tailCost (suffix k n x i) H := by
  have h : (orbit H).Nonempty := ⟨H,orbitSelf H⟩
  have u : representative (orbit H) ∈ orbit H := by
    rw [representative,dif_pos h]
    exact h.choose_spec
  obtain ⟨σ,_,w⟩ := mem_image.mp u
  rw [←w,moveCost]

def orbitPrice (s : Boxes n) :=
  ∑ o ∈ s.image orbit, ((s.filter (fun H => orbit H=o)).card : ℚ) *
    tailCost (suffix k n x i) (representative o)

theorem collectOrbits (s : Boxes n) :
    (∑ H ∈ s, tailCost (suffix k n x i) H) = orbitPrice k x i s := by
  have m (H : Box n) (u : H ∈ s) : orbit H ∈ s.image orbit := mem_image_of_mem _ u
  rw [←sum_fiberwise_of_maps_to m,orbitPrice]
  apply sum_congr rfl
  intro o _
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro H a
  rw [←(mem_filter.mp a).2,representativeCost]

theorem groupedRoles (hi : i<44) (g : List Cover.Tile) (f : Fin g.length ↪ Fin n) :
    priceBoxes (roleRule k x i g hi f).yes = orbitPrice k x i (frontRule k x i g hi f).yes :=
  (splitRoles k x i g hi f).trans (collectOrbits k x i _)
#print axioms groupedRoles
end

variable {n : ℕ} {Q : Bucket n → Prop}

def overlap (G H : Ticket → Prop) := probability (fun y => G y ∧ H y)

theorem pairedCost (r : Rule Q) (H : Box n) :
    tailCost Q H = ∑ G ∈ r.yes, ∏ a, overlap (G a) (H a) := by
  have eq : (fun b => history H b ∧ Q b)=(fun b => Q b ∧ history H b) := by
    funext b
    exact propext and_comm
  rw [tailCost,eq,r.pass.join (history H)]
  apply sum_congr rfl
  intro G _
  have f : (fun b => history G b ∧ history H b) = history (meetBox G H) :=
    funext fun b => propext (meetHistory G H b).symm
  rw [tailCost,f,historyProb]
  rfl

theorem transferCost (r : Rule Q) (H F : Box n) (c : Fin n → ℚ)
    (nn : ∀ a, 0≤c a)
    (fee : ∀ G ∈ r.yes, ∀ a, overlap (G a) (H a) ≤ c a * overlap (G a) (F a)) :
    tailCost Q H ≤ (∏ a, c a) * tailCost Q F := by
  rw [pairedCost r H,pairedCost r F,mul_sum]
  apply sum_le_sum
  intro G hg
  rw [←prod_mul_distrib]
  exact prod_le_prod (fun _ _ => probNN _) (fun a _ => fee G hg a)

variable (k : Fin 3) (x : Ticket) (i : ℕ)
structure Projection (H F : Box n) where
  σ : Equiv.Perm (Fin n)
  c : Fin n → ℚ
  nn : ∀ a, 0 ≤ c a
  fee : ∀ G ∈ (suffixRule k n x i).yes, ∀ a,
    overlap (G a) (H (σ a)) ≤ c a * overlap (G a) (F a)

theorem projected {H F : Box n} (p : Projection k x i H F) :
    tailCost (suffix k n x i) H ≤ (∏ a, p.c a) * tailCost (suffix k n x i) F := by
  rw [←moveCost k x i p.σ H]
  exact transferCost (suffixRule k n x i) (H ∘ p.σ) F p.c p.nn p.fee
#print axioms projected
end

section
variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ) {α : Type} [DecidableEq α]
structure Contract (s : Boxes n) (states : Finset α) where
  tag : Box n → α
  model : α → Box n
  maps : ∀ H ∈ s, tag H ∈ states
  certificate : ∀ H ∈ s, Projection k x i H (model (tag H))
  weight : Box n → ℚ
  paid : ∀ H, ∀ m : H ∈ s, (∏ a, (certificate H m).c a) ≤ weight H
  incoming : α → ℚ
  power : α → ℚ
  total : ∀ z ∈ states, (∑ H ∈ s.filter (fun H => tag H=z), weight H) ≤ incoming z
  price : ∀ z ∈ states, tailCost (suffix k n x i) (model z) ≤ power z

variable {k x i} {s : Boxes n} {states : Finset α}
theorem contraction (r : Contract k x i s states) :
    ∑ H ∈ s, tailCost (suffix k n x i) H ≤ ∑ z ∈ states, r.incoming z * r.power z := by
  rw [←sum_fiberwise_of_maps_to r.maps]
  apply sum_le_sum
  intro z hz
  let f := s.filter (fun H => r.tag H=z)
  have nn (H : Box n) (m : H ∈ f) : 0 ≤ r.weight H := by
    have a := (mem_filter.mp m).1
    exact (prod_nonneg (fun j _ => (r.certificate H a).nn j)).trans (r.paid H a)
  refine le_trans (b:= (∑ H ∈ f, r.weight H) * tailCost (suffix k n x i) (r.model z)) ?_ ?_
  · rw [sum_mul]
    apply sum_le_sum
    intro H m
    obtain ⟨a,e⟩ := mem_filter.mp m
    rw [←e]
    exact (projected _ _ _ (r.certificate H a)).trans
      (mul_le_mul_of_nonneg_right (r.paid H a) (probNN _))
  exact mul_le_mul (r.total z hz) (r.price z hz) (probNN _)
    ((sum_nonneg nn).trans (r.total z hz))

theorem contractRoles (hi : i<44) (g : List Cover.Tile) (f : Fin g.length ↪ Fin n)
    (r : Contract k x i (frontRule k x i g hi f).yes states) :
    priceBoxes (roleRule k x i g hi f).yes ≤
      ∑ z ∈ states, r.incoming z * r.power z :=
  (splitRoles k x i g hi f).trans_le (contraction r)
#print axioms contractRoles
end

variable {n : ℕ} {P Q : Bucket n → Prop}
def readsTo (t : ℕ) (p : Ticket → Prop) :=
  ∀ u, t≤u → ∀ m y (b : Bits m), p y ↔ p (Wide.replace y u b)

def readsBoxes (t : Fin n → ℕ) (s : Boxes n) := ∀ H ∈ s, ∀ a, readsTo (t a) (H a)
def reads (t : Fin n → ℕ) (p : Rule P) := readsBoxes t p.yes ∧ readsBoxes t p.no

variable {t : Fin n → ℕ} {p : Rule P} {q : Rule Q}
theorem readsBoxes.meet {s w : Boxes n} (a : readsBoxes t s) (b : readsBoxes t w) :
    readsBoxes t (crossBoxes s w) := by
  intro H h i u d m y z
  obtain ⟨⟨A,B⟩,v,rfl⟩ := mem_image.mp h
  exact and_congr (a A (mem_product.mp v).1 i u d m y z)
    (b B (mem_product.mp v).2 i u d m y z)

theorem readsBoxes.plus {s w : Boxes n} (a : readsBoxes t s) (b : readsBoxes t w) :
    readsBoxes t (s ∪ w) := fun H h => (mem_union.mp h).elim (a H) (b H)

theorem reads.cast (a : reads t p) (e : ∀ b, P b ↔ Q b) : reads t (p.applyIff e) := by
  have eq := funext fun b => propext (e b)
  subst Q
  exact a

theorem reads.flip (a : reads t p) : reads t p.flip := ⟨a.2,a.1⟩
theorem reads.both (a : reads t p) (b : reads t q) : reads t (p.both q) :=
  ⟨a.1.meet b.1,a.2.plus (a.1.meet b.2)⟩
theorem reads.either (a : reads t p) (b : reads t q) : reads t (p.either q) :=
  (a.flip.both b.flip).flip.cast _

theorem readsAt (a : Fin n) (f : Ticket → Prop) (h : readsTo (t a) f) :
    reads t (atLabel a f) := by
  constructor <;> intro H m j u hu d y z <;> rw [mem_singleton.mp m]
  · apply imp_congr_right
    intro e
    subst j
    exact h u hu d y z
  apply imp_congr_right
  intro e
  subst j
  exact not_congr (h u hu d y z)

theorem readsEvery {α : Type} (s : List α) (f : α → Bucket n → Prop)
    (w : ∀ a, Rule (f a)) (h : ∀ a ∈ s, reads t (w a)) :
    reads t (Rule.every s f w) := by
  induction s with
  | nil =>
    rw [Rule.every]
    apply reads.cast
    simp [reads,readsBoxes,unitRule,readsTo]
  | cons a l ih =>
    rw [Rule.every]
    exact ((h a (by simp)).both (ih (fun j m => h j (by simp [m])))).cast _

theorem readsRequest (f : Ticket → Prop) (h : ∀ a, readsTo (t a) f) :
    reads t (request n f) := by
  unfold request Rule.some
  apply reads.cast
  apply reads.flip
  exact readsEvery _ _ _ (fun a _ => (readsAt a f (h a)).flip)
#print axioms readsRequest
end

section
variable (k : Fin 3) {n : ℕ} (x : Ticket) (t : Fin n → ℕ)

theorem readShallow (j : ℕ) (hj : j<44) (low : ∀ a, j+1≤t a) :
    reads t (shallowRule k n x j) := by
  unfold shallowRule
  apply reads.either
  · apply reads.either
    · apply readsRequest
      intro a u d m y b
      simp only [Wide.start k y u b ((low a).trans d) (by omega)]
    apply readsRequest
    intro a u d m y b
    have h := low a
    have e : Sibling (Event.path k (Wide.replace y u b)) j=Sibling (Event.path k y) j := by
      unfold Sibling
      rw [Wide.start k y u b (by omega : j≤u) (by omega)]
      change step _ (!Event.turn _ _) = _
      rw [Wide.before y u b (by omega : j<u) (by omega)]
      rfl
    simp only [e]
    unfold Event.digits
    rw [Wide.ranks]
  unfold Rule.bits
  apply reads.cast
  apply reads.both <;> apply readsRequest <;> intro a u d m y b <;>
    simp only [Wide.start k y u b ((low a).trans d) (by omega)]

theorem readFirst (i : ℕ) (hi : i<44) (low : ∀ a, i+1≤t a) :
    reads t (firstRule k n x i hi) := by
  unfold firstRule
  apply reads.cast
  apply reads.both
  · apply readsEvery
    intro j u
    have d := List.mem_range.mp u
    exact readShallow k x t j (by omega) (fun a => (Nat.succ_le_succ d.le).trans (low a))
  exact (readShallow k x t i hi low).flip

theorem readFront (i : ℕ) (hi : i<44) (g : List Cover.Tile) (f : Fin g.length ↪ Fin n)
    (low : ∀ a, i+1≤t a)
    (markers : ∀ j, i+1+(g.get j).1 ≤ t (f j))
    (last : ∀ j, i+1+(g.get j).1 ≤ 46) :
    reads t (frontRule k x i g hi f) := by
  apply reads.both (readFirst k x t i hi low)
  apply readsEvery
  intro j _
  apply readsAt
  intro u d m y b
  unfold occupied
  rw [Wide.start k y u b ((markers j).trans d) (last j)]

theorem frontFree (i : ℕ) (hi : i<44) (g : List Cover.Tile) (f : Fin g.length ↪ Fin n)
    (low : ∀ a, i+1≤t a)
    (markers : ∀ j, i+1+(g.get j).1 ≤ t (f j))
    (last : ∀ j, i+1+(g.get j).1 ≤ 46)
    (H : Box n) (e : H ∈ (frontRule k x i g hi f).yes) (a : Fin n) :
    Exposed k (t a) (H a) :=
  fun u d m y b => ((readFront k x t i hi g f low markers last).1 H e a u d m y b).mp
#print axioms frontFree
end

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

def alternate (y : Site) (b : Bool) : Site := ⟨(y.val+1024+b.toNat)%2049,by omega⟩
theorem eitherParent {x y : Site} {b : Bool} (p : Pair x (step y b)) :
    x=y ∨ x=alternate y b := by
  obtain ⟨c,q⟩ : ∃ c, step x c=step y b := by
    rcases p with e|e
    · exact ⟨false,e.symm⟩
    exact ⟨true,e.symm⟩
  by_cases z : c=b
  · subst c
    have u := childInjective (eqChild _ _ _ _ q)
    left
    apply Fin.ext
    unfold Geometry.same at u
    omega
  right
  have u : Geometry.same x.val (y.val+(1024:ℤ)+b.toNat) := by
    apply (otherParent (bitNat b)).mp
    rw [show 1-(b.toNat:ℤ) = c.toNat by cases c <;> cases b <;> simp_all]
    exact eqChild _ _ _ _ q
  apply Fin.ext
  unfold Geometry.same at u
  unfold alternate
  dsimp
  omega

variable (k : Fin 3) {n : ℕ} (x : Ticket)

def lastPair (b : Bucket n) :=
  ∀ c, ∃ a, Pair ((Event.path k (b a)).site 45) (step (Event.terminal k x).mid c)

theorem lastPairOfGuard (b : Bucket n) (e : Guard (Event.terminal k ∘ b) (Event.terminal k x)) :
    lastPair k x b := by
  obtain ⟨⟨u,p⟩,⟨v,q⟩,_⟩ := e
  have mid (y : Ticket) : (Event.path k y).site 45=(Event.terminal k y).mid :=
    (Event.path k y).follows 44
  intro c
  by_cases d : c=(Event.terminal k x).v
  · refine ⟨v,?_⟩
    rw [mid,d]
    rcases q with ⟨w,_⟩|⟨w,_⟩
    · simp only [End.leaf,End.sib,Function.comp_apply] at w <;> rw [←w] <;> exact pairStep _ _
    simp only [End.leaf,End.sib,Function.comp_apply] at w <;> rw [←w] <;> exact pairStep _ _
  refine ⟨u,?_⟩
  rw [mid,show c= !(Event.terminal k x).v by cases c <;> cases z : (Event.terminal k x).v <;> simp_all]
  rcases p with w|⟨w,_⟩
  · simp only [End.leaf,End.sib,Function.comp_apply] at w <;> rw [←w] <;> exact pairStep _ _
  simp only [End.leaf,End.sib,Function.comp_apply] at w <;> rw [←w] <;> exact pairStep _ _
#print axioms lastPairOfGuard
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
