import Uniform2754HighSourceOrbitFirstAssign
import Uniform2754HighSourceOrbitFirstGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
abbrev Family (n : ℕ) := Fin n → Ticket → Prop
def matched (f : FrameOf) (k : Fin 3) (t : ℕ) (g : ℤ) (z : Spot) (x : Ticket) :=
  0 ≤ z.2 ∧ z.2 ≤ g*size z.1 ∧ touched f k t z.1 z.2 x

def assignedFresh (f : FrameOf) (k : Fin 3) (t : ℕ) (g : ℤ) (H : Family n)
    (s : Finset Spot) (U : Finset (Fin n)) (b : Bucket n) :=
  history H b ∧ ∃ e : ↥U ≃ ↥s, ∀ i : ↥U,matched f k t g (e i).val (b i.val)

theorem freshUnion (k : Fin 3) (H : Family n) (s : Finset Spot) (T : Finset (Fin n))
    (U : Finset (Fin n)) (sub : U ⊆ T) (card : U.card=s.card) (r : Fin n → ℚ)
    (hit : ∀ a ∈ T, ∀ z∈s, probability (fun x => H a x ∧ matched f k t g z x)
      ≤ probability (H a) * r a) :
    probability (assignedFresh f k t g H s U) ≤
      probability (history H) * (s.card.factorial:ℚ) * ∏ a ∈ U,r a := by
  let e : ↥U ≃ ↥s := Fintype.equivOfCardEq (by simp [card])
  let Q (σ : Equiv.Perm ↥s) (b : Bucket n) :=
    history H b ∧ ∀ i : ↥U, matched f k t g (σ (e i)).val (b i.val)
  have bound (σ : Equiv.Perm ↥s) : probability (Q σ) ≤
      probability (history H) * ∏ a∈U,r a := by
    let P (a : Fin n) (x : Ticket) :=
      if h : a∈U then matched f k t g (σ (e ⟨a,h⟩)).val x else False
    refine le_trans ?_ (historyHit U U (Subset.refl _) H P r ?_)
    · apply probMono
      intro b m
      refine ⟨m.1,?_⟩
      intro a ha
      simp only [liveSet,mem_filter]
      exact ⟨ha,by simpa [P,ha] using m.2 ⟨a,ha⟩⟩
    intro a ha
    simpa only [P,dif_pos ha] using hit a (sub ha) _ (σ (e ⟨a,ha⟩)).property
  have sum := bucketUnion (assignedFresh f k t g H s U) univ Q
    (fun _ => probability (history H) * ∏ a∈U,r a) (by
      rintro b ⟨h,w,v⟩
      exact ⟨e.symm.trans w,mem_univ _,h,fun z => by simpa using v z⟩) (fun σ _ => bound σ)
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_coe,nsmul_eq_mul] at sum
  exact sum.trans (le_of_eq (by ring))

theorem freshPrice (k : Fin 3) (H : Family n) (s : Finset Spot) (T : Finset (Fin n))
    (r : Fin n → ℚ)
    (hit : ∀ a ∈ T, ∀ z∈s, probability (fun x => H a x ∧ matched f k t g z x)
      ≤ probability (H a) * r a) :
    charge f k t g (history H) T s ≤ probability (history H) * orderedCost T r s.card := by
  rw [orderedCost,subsetCost,←mul_assoc,mul_sum]
  refine bucketUnion _ _ (assignedFresh f k t g H s) _ ?_
    (fun U h => freshUnion k H s T U (mem_powersetCard.mp h).1 (mem_powersetCard.mp h).2 r hit)
  rintro b ⟨old,a,m⟩
  let U := univ.image a
  have sub : U ⊆ T := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (m j).1
  have card : U.card=s.card := by simp [U,card_image_of_injective _ a.injective]
  let g' (x : ↥s) : ↥U := ⟨a x,mem_image_of_mem _ (mem_univ _)⟩
  have onto : Function.Bijective g' := by
    constructor
    · intro z y same
      exact a.injective (congrArg (fun x : ↥U => x.val) same)
    intro z
    obtain ⟨i,_,e⟩ := mem_image.mp z.property
    exact ⟨i,Subtype.ext e⟩
  let e := Equiv.ofBijective g' onto
  refine ⟨U,mem_powersetCard.mpr ⟨sub,card⟩,old,e.symm,?_⟩
  intro i
  obtain ⟨x,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  exact (m x).2
#print axioms freshPrice
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def update (H : Family n) (a : Fin n) (P : Ticket → Prop) : Family n :=
  fun b y => H b y ∧ (b=a → P y)

theorem updateMass (H : Family n) (a : Fin n) (P : Ticket → Prop) (v : ℚ)
    (hit : probability (fun x => H a x ∧ P x) ≤ probability (H a)*v) :
    probability (history (update H a P)) ≤ probability (history H)*v := by
  have u := historyHit {a} {a} (Subset.refl _) H (fun _ => P) (fun _ => v)
    (by intro i hi;rw [mem_singleton] at hi;subst i;exact hit)
  rw [prod_singleton] at u
  refine le_trans (probMono ?_) u
  intro b m
  refine ⟨fun i => (m i).1,?_⟩
  intro i hi
  exact mem_filter.mpr ⟨hi,(m i).2 (mem_singleton.mp hi)⟩

def rateTest (f : FrameOf) (k : Fin 3) (t : ℕ) (g : ℤ) (H : Family n) (a : Fin n)
    (z : Spot) (v : ℚ) :=
  probability (fun x => H a x ∧ matched f k t g z x) ≤ probability (H a)*v

theorem gateFromHistory (k : Fin 3) {o A c : ℚ} (ho : 0 ≤ o) (ha : 0 ≤ A)
    {r : Fin n → Spot → ℚ} (hr : ∀ a z,0 ≤ r a z) (v : Fin n → ℚ)
    (F : Finset (Fin n)) (D : Finset Spot) (cost : ∀ i ≤ D.card, orderedCost F v i ≤ A*o^i)
    (ys : List (Fin n)) (distinct : ys.Nodup) (T : Finset (Fin n)) (rem : T \ ys.toFinset = F)
    (H : Family n) (P : Bucket n → Prop) (cov : ∀ b, P b → history H b)
    (s : Finset Spot) (ss : s ⊆ D)
    (seen : ∀ a∈ys, ∀ x∈D,rateTest f k t g H a x (r a x))
    (fresh : ∀ a∈F, ∀ x∈D,rateTest f k t g H a x (v a))
    (pay : probability (history H)*A ≤ c) :
    gate f k t g o r ys P T s c := by
  induction ys generalizing H P s T c with
  | nil =>
    rw [gate]
    simp only [List.toFinset_nil,sdiff_empty] at rem
    subst T
    have z := freshPrice (f:=f) (t:=t) (g:=g) k H s F v (fun a u x l => fresh a u x (ss l))
    refine le_trans (b:=charge f k t g (history H) F s) ?_ ?_
    · exact probMono fun b m => ⟨cov b m.1,m.2⟩
    refine z.trans ?_
    have h := mul_le_mul_of_nonneg_left (cost _ (card_le_card ss)) (probNN (history H))
    rw [←mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right pay (pow_nonneg ho _))
  | cons a ys ih =>
    rw [gate]
    have eq : T.erase a \ ys.toFinset=F := by
      rw [←rem]
      ext x
      simp only [mem_sdiff,mem_erase,List.mem_toFinset,List.mem_cons]
      tauto
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp distinct
    have before := fun i (u : i∈ys) => seen i (List.mem_cons_of_mem _ u)
    refine ⟨ih nd _ eq H P cov s ss before fresh pay,?_⟩
    intro x hx
    let m := matched f k t g x
    let H' := update H a m
    have keep (j : Fin n) (aj : j ≠ a) : H' j=H j := by
      funext y; exact propext ⟨fun v => v.1,fun v => ⟨v,fun h => (aj h).elim⟩⟩
    refine ih nd _ eq H' _ ?_ _ ((erase_subset x s).trans ss) ?_ ?_ ?_
    · intro b e j
      refine ⟨cov b e.1 j,?_⟩
      intro h
      subst j
      exact e.2
    · intro j hj y hy
      have aj : j ≠ a := by intro u;subst j;contradiction
      unfold rateTest
      rw [keep j aj]
      exact before j hj y hy
    · intro j hj y hy
      have aj : j ≠ a := by
        rw [←eq] at hj
        exact (mem_erase.mp (mem_sdiff.mp hj).1).1
      unfold rateTest
      rw [keep j aj]
      exact fresh j hj y hy
    have b := updateMass H a m (r a x) (seen a (by simp) x (ss hx))
    refine le_trans (mul_le_mul_of_nonneg_right b ha) ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right pay (hr _ _)
#print axioms gateFromHistory
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
