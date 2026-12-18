import Uniform2754ChainRepairGapStencil
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired
variable {j b c : ℕ} {A : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {g : Fin n → Status} {d : Fin n → ℤ} {z : Fin n}

structure LivePacket (k : Fin 3) (A : Fin n → Finset (Core k)) (w : Path) (j : ℕ)
    (M : Fin n → ℚ) (g : Fin n → Status) (d : Fin n → ℤ) (z : Fin n) : Prop where
  stage : ∀ a, Slice k (A a) w j (M a) (g a)
  priced : ∀ a, Offset k (A a) w j (g a) (d a)
  unique : ∀ a,g a≠.centered → g a≠.pending → atTime (j+1) (g a)=j+1 → d a=1 → a=z
def LivePacket.actual (p : LivePacket k A (Event.path k x) j M g d z) (hj : j<44) :
    Incoming k n j x (onCore k ∘ A) := by
  refine ⟨free g,live g,fun a => atTime (j+1) (g a),d,z,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact disjoint_left.mpr fun _ h u => by
      have c := (mem_filter.mp h).2
      have q := (mem_filter.mp u).2
      simp_all
  · exact fun a => visibleCore (p.stage a).closed (p.stage a).ceiling hj
  · intro a h
    ext y
    rw [Function.comp_apply,onCore,(p.stage a).virgin (mem_filter.mp h).2,drawSite _ _ _ (by omega)]
    simp [←Fin.val_inj,Event.path]
  · intro a h y e
    rw [←drawSite _ _ _ hj]
    exact (p.stage a).live (mem_filter.mp h).2 _ e
  · intro a h t l _
    have f := (p.stage a).closed
    rw [(mem_filter.mp h).2] at f
    exact stableCore f l
  · intro a h
    have o := outside a h
    cases e : g a with
    | released b i rad mark =>
      obtain ⟨_,q,r,_⟩ := (p.stage a).freed _ _ _ _ e
      obtain ⟨_,lo,hi,_⟩ := p.priced a _ _ _ _ e
      have := r.1
      simp only [atTime]
      omega
    | _ => simp [e] at o
  · intro a h y m
    have o := outside a h
    cases e : g a with
    | released b i rad mark =>
      have q := ((p.stage a).freed _ _ _ _ e).2.1
      simp only [atTime]
      rw [←drawSite k y _ (by omega)]
      exact (p.priced a _ _ _ _ e).2.2.2 _ m
    | _ => simp [e] at o
  · exact fun a h => p.unique a (outside a h).1 (outside a h).2
  exact fun a _ _ l _ => stableCore (p.stage a).closed ((p.stage a).ceiling.trans l)

#print axioms LivePacket.actual

end Forest
namespace Forest
open Paired Paired.Forest
variable {b c : ℕ} {z : Core k} {A S T : Fin n → Finset (Core k)}
    {M : Fin n → ℚ} {g : Fin n → Status} {m : Paired.Mask} {l : Paired.Labeling m (Fin n)}
    {f : Fin 4 → Bool}

theorem buildLive (hn : 0<n) (hb : b<11) 
    (u : ∀ a,Package (routeOf k) Prod.fst (routeOf k z) (S a) (A a) b (M a) (g a))
    (ne : ∀ a,(T a).Nonempty) (sub : ∀ a,T a⊆S a)
    (i : Paired.Choices g (Event.width k) b f (Paired.role l))
    (fit : ∀ a,∀ x∈T a,Short b c z x (Paired.picked i a)) :
    let q := Paired.picked i
    let D := fun a => includeSlice b c z (A a) (q a)
    let N := fun a => M a*shortCost (Event.width k) b c (g a) (mark4 q a) (q a)
    (∀ a,T a⊆D a) ∧ ∃ d inner,LivePacket k D (routeOf k z) (4*b+c) N (afterwards b g mark4 q) d inner := by
  intro q D N
  have inc (a) : T a⊆D a := fun x h =>
    includeMem ((u a).carry.1 (sub a h)) (fit a x h)
  have v (a) : Slice k (D a) (routeOf k z) (4*b+c) (N a) (afterwards b g mark4 q a) :=
    deliver (u a) (ne a) (sub a) (fit a) hb _ (safe4 q a)
  choose d off using fun a => (v a).select ((ne a).mono (inc a))
  let P := fun a => ∃ x,q a=.muted c false x
  have pick : ∃ j,∀ a,P a → a=j := by
    by_cases e : ∃ j,P j
    · obtain ⟨j,y,e⟩ := e
      have r : ∀ a,P a → ∃ t : Fin 4,Paired.role l a=some (t,false) ∧ t.val=c := by
        rintro a ⟨x,m⟩
        have r : q a∈Paired.offers (g a) (Event.width k) b f (Paired.role l a) := List.get_mem .. 
        rw [m] at r
        exact innerRole r
      obtain ⟨t,k,s⟩ := r j ⟨_,e⟩
      refine ⟨j,fun a h => ?_⟩
      obtain ⟨w,m,t'⟩ := r a h
      exact roleUnique l _ _ _ _ _ m k (t'.trans s.symm)
    exact ⟨⟨0,hn⟩,fun a h => (e ⟨a,h⟩).elim⟩
  obtain ⟨j,hj⟩ := pick
  refine ⟨inc,d,j,v,off,?_⟩
  intro a h₁ h₂ t e
  obtain ⟨x,m⟩ := ne a
  have o := off a
  rw [e] at o
  apply hj
  refine singleInner (g a) (fit a x m) h₁ h₂ t o (inc a m) ?_
  have f := (u a).carry.depth
  generalize g a=t at f ⊢
  cases t <;> simp [atTime,Paired.Forest.stop] at f ⊢ <;> exact f
#print axioms buildLive
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Native
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {k : Fin 3} {n c : ℕ} {b : Fin 11} {z : Core k} {g : Fin n → Status} {P : Occurrence}

def shortQuote (c : ℕ) (z : Core k) (b : Fin 11) (V : (Fin n → Status) → ℚ)
    (e : Bool) (g : Fin n → Status) (y : Row (Fin n) b) :=
  ∑ v ∈ univ.filter (fun v : Cases z b g e => allowed c v y),
    branchFee (Event.width k) b.val c g (selected v) * V (afterwards b.val g mark4 (selected v))

def Paid (k : Fin 3) (n : ℕ) (b : Fin 11) (c : ℕ) (P : Occurrence)
    (V : (Fin n → Status) → ℚ) :=
  ∀ (z : Core k) (s : Ranks (Fin n)) (A T : Fin n → Finset (Core k)) (M : Fin n → ℚ)
    (g : Fin n → Status) (d : Fin n → ℤ) (inner : Fin n) ,
    LivePacket k A (routeOf k z) (4*b.val+c) M g d inner →
    (∀ a,T a⊆A a) →
    ∑ x∈Fintype.piFinset T,fixedCell (4*b.val+c) (b.val+1) z s P x ≤ (∏ a,M a)*V g

theorem partialPaid (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    {A S : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    (u : ∀ a,Package (routeOf k) Prod.fst (routeOf k z) (S a) (A a) b.val (M a) (g a))
     {V : (Fin n → Status) → ℚ}
    (nn : ∀ g,0 ≤ V g) (pay : Native.Paid k n b c P V)
    (e : Bool) (y : Row (Fin n) b) (r : Ranks (Fin n)) :
    ∑ x ∈ Fintype.piFinset S,priorCell c z e b r y P x ≤
      (∏ a,M a)*Native.shortQuote c z b V e g y := by
  refine (partialPartition hc hp u e y r).trans ?_
  rw [Native.shortQuote,mul_sum]
  apply sum_le_sum
  intro v _
  let T := localSet c v S
  by_cases ne : ∀ a,(T a).Nonempty
  · have sub : ∀ a,T a⊆S a := fun _ => filter_subset ..
    have fit : ∀ a,∀ x∈T a, Short b.val c z x (picked v.2.2 a) :=
      fun _ _ h => (mem_filter.mp h).2
    obtain ⟨inc,d,i,q⟩ := buildLive hn b.isLt u ne sub v.2.2 fit
    rw [←mul_assoc,branchFee,←prod_mul_distrib]
    exact pay z _ _ _ _ _ d i q inc
  have h : Fintype.piFinset (localSet c v S)=∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun x e => ne (fun a => ⟨x a,Fintype.mem_piFinset.mp e a⟩)
  rw [h,sum_empty]
  exact mul_nonneg (prod_nonneg fun a _ => (Nat.cast_nonneg _).trans
    (totalHistory (widthOK k) z.1.isLt (u a).carry.exact)) (mul_nonneg (branchPos ..) (nn ..))

#print axioms Native.partialPaid
open Cut
def partialBill (c : ℕ) (z : Core k) (b : Fin 11) (V : (Fin n → Status) → ℚ) :
    Bill (Fin n) := fun e g => avg (Native.shortQuote c z b V e g)

variable {V : (Fin n → Status) → ℚ}
theorem partialBillPos (nn : ∀ g,0 ≤ V g) (z : Core k) (e : Bool) (g : Fin n → Status) :
    0 ≤ Native.partialBill c z b V e g := by
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (branchPos ..) (nn _)) (by positivity)

theorem conditioned (hn : 0<n) (hc : c<4)
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    (nn : ∀ g,0 ≤ V g) (pay : Native.Paid k n b c P V) (z : Core k) :
    let T := resample k n (4*b.val+c) P z
    ∀ (r : Ranks (Fin n)) (e : Bool) (S A : Fin n → Finset (Core k)) (M : Fin n → ℚ) (g : Fin n → Status),
      (∀ a, Package (routeOf k) Prod.fst (routeOf k z) (S a) (A a) b.val (M a) (g a)) →
      ∑ x∈Fintype.piFinset S,entered (routeOf k z) b.val T b.val r e (routeOf k ∘ x) ≤
        (∏ a,M a)*Native.partialBill c z b V e g := by
  intro T r e S A M g u
  have h := avgMono (fun y => Native.partialPaid hn hc hp u nn pay e y r)
  rw [avgTimes] at h
  refine le_trans (le_of_eq ?_) h
  unfold T
  simp_rw [fixedAvg]
  unfold priorCell avg
  rw [sum_comm (s:=univ) (t:=Fintype.piFinset S),sum_div]
  exact sum_congr rfl fun _ _ => by rw [←mul_sum,mul_div_assoc]

def menuFee (b : Fin 11) (c u : ℕ) (f : Bits 4) (V : (Fin n → Status) → ℚ)
    (e : Bool) (g : Fin n → Status) := avg (fun y : Row (Fin n) b =>
  ∑ v ∈ univ.filter (eligible b c u f g e y),
    branchFee u b.val c g (picked v.2.2) * V (afterwards b.val g mark4 (picked v.2.2)))

def exitBill (b : Fin 11) (c u : ℕ) (V : (Fin n → Status) → ℚ)
    (x : Coin) : Bill (Fin n) := Native.menuFee b c u (stencil b.val (x.1 b)) V

theorem stencilEq (z : Core k) (d : Bool) (e : Bool) (g : Fin n → Status) :
    Native.partialBill c z b V e g =
      Native.exitBill b c (Event.width k) V (takeChanges (z.2,d)) e g := by
  rw [Native.exitBill,corrected]
  rfl

theorem stencilFresh (u : ℕ) :
    Fresh b.val (Native.exitBill b c u V) := by
  intro i hi x f
  have eq : b≠i := by intro e;subst i;omega
  simp only [Native.exitBill,Function.update_of_ne eq]

theorem stencilMean (u : ℕ) (e : Bool) (g : Fin n → Status) :
    avg (fun x => Native.exitBill b c u V x e g) =
      avg (fun f => Native.menuFee b c u (stencil b.val f) V e g) := by
  rw [swapMean b]
  simp only [Native.exitBill,Function.update_self,avgConst]


def last (b : Fin 11) (c u : ℕ) (V : (Fin n → Status) → ℚ) : Local (Fin n) :=
  fun i _ g => avg (fun f => Native.menuFee b c u (stencil b.val f) V i g)

#print axioms Native.conditioned
#print axioms Native.stencilMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Native
