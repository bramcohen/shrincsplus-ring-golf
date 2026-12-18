import Uniform2754ChainOrderedProofNativeRebid
import Uniform2754ChainOrderedProofNativeTail
import Uniform2754ChainOrderedProofCohort44
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Paired.Forest (fixedCell patchCore)
open Reentry.Paired.Forest.Single.Native

theorem onCoreTail {A : Fin n → Finset (Core k)} (eq : v.H=onCore k ∘ A) : TailStable v := by
  intro i w c h
  rw [eq,Function.comp_apply,onCore,finishDraw]
  rw [eq] at h
  exact h

theorem activeBucketCore (k : Fin 3) (B : ℕ) (s : Ranks (Fin n)) (h : Bucket n) (i : Fin n) :
    (draw k (activeBucket k B s h i)).1=(draw k (h i)).1 := by
  rw [activeBucket,activeTicket,Equiv.apply_symm_apply]

theorem activeBucketSite (k : Fin 3) (B : ℕ) (s : Ranks (Fin n)) (h : Bucket n)
    (i : Fin n) (t : ℕ) (ht : t≤45) :
    (Event.path k (activeBucket k B s h i)).site t=(Event.path k (h i)).site t := by
  by_cases e : t≤44
  · rw [←drawSite k _ t e,←drawSite k _ t e,activeBucketCore]
  rw [show t=44+1 by omega,(Event.path k (activeBucket k B s h i)).follows 44,(Event.path k (h i)).follows 44,
    ←drawSite k _ 44 le_rfl,←drawSite k _ 44 le_rfl,activeBucketCore]
  have u : (Event.path k (activeBucket k B s h i)).dir 44=(Event.path k (h i)).dir 44 := by
    change (draw k (activeBucket k B s h i)).2.2.1.1=(draw k (h i)).2.2.1.1
    rw [activeBucket,activeTicket,Equiv.apply_symm_apply]
  rw [u]

theorem activeGuard (k : Fin 3) (B : ℕ) (s : Ranks (Fin n)) (h : Bucket n) (y : Ticket) :
    shortGuard k y (activeBucket k B s h)=shortGuard k y h := by
  have eq : (fun i => closeTag k (activeBucket k B s h i)) = (fun i => closeTag k (h i)) := by
    funext i
    rw [closeTag,activeBucketSite k B s h i 44 (by decide),activeBucket,activeTicket,Equiv.apply_symm_apply]
    rfl
  rw [shortGuard,eq];rfl

theorem activeTicketFinish (k : Fin 3) (B : ℕ) (s : Vector11) (x : Ticket) (z : Core k) (j : ℕ)
    (c : Col) :
    activeTicket k (patchCore j z (draw k (finishColumn k x c)).1) B s (finishColumn k x c) =
      finishColumn k (activeTicket k (patchCore j z (draw k x).1) B s x) c := by
  apply (draw k).injective
  simp only [finishDraw,activeTicket,Equiv.apply_symm_apply]

theorem oldBatch {A : Fin n → Finset (Core k)} (eq : v.H=onCore k ∘ A)
    (B : ℕ) (s : Ranks (Fin n)) (h : Bucket n)
    (mem : Reentry.Uniform2754.HighSource.history v.H h) :
    Reentry.Uniform2754.HighSource.history v.H (activeBucket k B s h) := by
  intro i
  rw [eq,Function.comp_apply,onCore,activeBucketCore]
  rw [eq] at mem
  exact mem i

theorem oldSlots {A : Fin n → Finset (Core k)} (eq : v.H=onCore k ∘ A)
    (B : ℕ) (s : Ranks (Fin n)) (h : Bucket n)
    (mem : Reentry.Uniform2754.HighSource.history v.H h)
    (e : realization k x j (span j) (activeBucket k B s h) xs) :
    h ∈ Fintype.piFinset (populationBatch v xs) := by
  refine Fintype.mem_piFinset.mpr fun i => (takeTicket _ _).mpr ⟨mem i,?_⟩
  intro u hu z
  rw [←z]
  have a := Cover.Band.Trail.after _ e _ hu
  have l : u.i < min 11 (45-j) := a.1.1
  unfold matchesAt
  rw [←activeBucketSite k B s h u.key _ (by omega)]
  exact a.1.2.2.2

namespace Close

theorem bindGuard {A : Fin n → Finset (Core k)} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n p.val x)
    (eq : v.H=onCore k ∘ A) (B : ℕ) (s : Ranks (Fin n))
    (F : Bucket n → ℚ) (h : ∀ y, F y ≤ if Reentry.Uniform2754.HighSource.history v.H y ∧
      evidence k p x (activeBucket k B s y) then shortGuard k x y else 0) :
    (∑ y, F y) ≤ ∑ L ∈ batches (p:=p) v, shortBatch (populationBatch v L) k x := by
  let f := fun (L : List (Cover.Mark (Fin n))) (b : Bucket n) =>
    if b ∈ Fintype.piFinset (populationBatch v L) then shortGuard k x b else 0
  have nn (L b) : 0 ≤ f L b := by unfold f;split;exact PhysicalRanks.fractionPos ..;exact le_rfl
  have step (L : List (Cover.Mark (Fin n))) :
      shortBatch (populationBatch v L) k x = ∑ b, f L b := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,univ_inter];rfl
  simp_rw [step]
  rw [sum_comm (s:=batches _)]
  refine sum_le_sum fun b _ => (h b).trans ?_
  split
  next e =>
    let L := chooseList k p x (activeBucket k B s b)
    have w : L ∈ batches (p:=p) v := mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,e.2,oldBatch v eq B s b e.1⟩)
    refine le_trans ?_ (single_le_sum (f:=fun L => f L b) (fun _ _ => nn ..) w)
    unfold f
    rw [if_pos]
    unfold L chooseList
    rw [dif_pos e.2]
    exact oldSlots v eq B s b e.1 e.2.2.choose_spec.1
  exact sum_nonneg fun _ _ => nn ..

theorem bindPrice {A : Fin n → Finset (Core k)} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n p.val x)
    (eq : v.H=onCore k ∘ A) (B : ℕ) (s : Ranks (Fin n))
    (F : Bucket n → ℚ) (h : ∀ y, F y ≤ if Reentry.Uniform2754.HighSource.history v.H y ∧
      evidence k p x (activeBucket k B s y) then shortGuard k x y else 0) (lo : 40≤p.val) :
    avg F ≤ probability (Reentry.Uniform2754.HighSource.history v.H)*allBaskets p v := by
  refine le_trans (div_le_div_of_nonneg_right (bindGuard v eq B s F h) (Nat.cast_nonneg _)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bySize v lo) (nonnegAvg _))
  rw [sum_div,mul_sum]
  apply sum_le_sum
  intro L hL
  obtain ⟨a,m,rfl⟩ := mem_image.mp hL
  obtain ⟨cert,real⟩ := (mem_filter.mp m).2
  rw [chooseList,dif_pos cert]
  have ne : cert.2.choose≠[] := by
    intro u
    have len := cert.2.choose_spec.2
    rw [u,List.length_nil] at len
    omega
  exact reducedNative _ cert.2.choose_spec.1 lo ne real (onCoreTail v eq)

variable {A : Fin n → Finset (Core k)} {z : Core k}
def anchor (j B : ℕ) (z : Core k) (s : Vector11) (x : Ticket) :=
  activeTicket k (patchCore (j+1) z (draw k x).1) B s x

theorem invoice (lo : 40≤p.val) (B : ℕ) (s : Ranks (Fin n))
    (x : Ticket) (h : Bucket n) :
    avg (fun c => Masks.ind (rebid p.val B z s A (deepAt p.val) (finishColumn k x c) h)) ≤
    if Reentry.Uniform2754.HighSource.history (onCore k ∘ A) h ∧
      evidence k p (anchor p.val B z s.2 x) (activeBucket k B s h)
      then shortGuard k (anchor p.val B z s.2 x) h else 0 := by
  let y := anchor p.val B z s.2 x
  have m (c : Col) (e : rebid p.val B z s A (deepAt p.val) (finishColumn k x c) h) :
      Reentry.Uniform2754.HighSource.history (onCore k ∘ A) h ∧
      evidence k p y (activeBucket k B s h) ∧
      Guard (Event.terminal k ∘ activeBucket k B s h) (Event.terminal k (finishColumn k y c)) := by
    have q := rebidApply s (deepAt p.val) (finishColumn k x c) h e
    rw [activeTicketFinish] at q
    exact ⟨q.1,closeExtract k y _ c lo q.2⟩
  split
  · rw [←activeGuard k B s,shortMean]
    exact avgMono fun c => indicMono fun e => (m c e).2.2
  next no =>
    have zero (c : Col) : Masks.ind (rebid p.val B z s A (deepAt p.val) (finishColumn k x c) h)=0 :=
      if_neg (fun e => no ⟨(m c e).1,(m c e).2.1⟩)
    simp only [zero,avgConst,le_refl]

theorem physicalPaid (lo : 40≤p.val) (B : ℕ) (s : Ranks (Fin n))
    {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {g : Fin n → Paired.Status} {d : Fin n → ℤ} {inner : Fin n}
    (packet : LivePacket k A (routeOf k z) p.val M g d inner) (sub : ∀ a,T a⊆A a)
    {q : ℚ} (nn : 0 ≤ q)
    (bound : ∀ x : Ticket, ∀ pre : Paired.Forest.Prefix (p.val+1) (routeOf k z) (Event.path k x),
        allBaskets p (packet.population p.isLt pre) ≤
        (∏ a, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g a):ℚ))*q) :
    ∑ a∈Fintype.piFinset T,fixedCell p.val B z s (deepAt p.val) a ≤ (∏ a,M a)*q := by
  refine coveredBill (b:=B) packet s (deepAt p.val) sub q nn ?_
  rw [refreshEnd k]
  refine le_trans (b := avg fun _ : Ticket => probability
    (Reentry.Uniform2754.HighSource.history (onCore k ∘ A)) *
    ((∏ a, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g a):ℚ))*q)) ?_
    (by rw [avgConst,mul_assoc])
  apply avgMono
  intro x
  unfold probability
  rw [Paired.swapAvg (A:=Col) (B:=Bucket n)]
  have pre := activePrefix (z:=z) p.val p.isLt (draw k x).1 B s.2 x
  let v := packet.population p.isLt pre
  refine le_trans (bindPrice (A:=A) (p:=p) v rfl B s _ (invoice (z:=z) (A:=A) lo B s x) lo) ?_
  exact mul_le_mul_of_nonneg_left (bound _ pre) (nonnegAvg _)

#print axioms physicalPaid
end Close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
