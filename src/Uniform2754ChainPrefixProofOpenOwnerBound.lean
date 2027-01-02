import Uniform2754ChainPrefixProofOpenEnvelope
import Uniform2754ChainRepairMarkPool
import Uniform2754HighSourceMixed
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
section
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]


variable (f : FrameOf) (t : ℕ) (g : ℤ) (H : Family n) (S : Finset Spot)
def anyHit (k : Fin 3) (y : Ticket) := ∃ z ∈ S, matched f k t g z y

theorem cappedHit (a : Fin n) (v : ℚ)
    (test : ∀ z ∈ S, rateTest f k t g H a z v) :
    probability (fun y => H a y ∧ anyHit f t g S k y) ≤
      probability (H a) * min 1 (S.card*v) := by
  rw [mul_min_of_nonneg _ _ (probNN _)]
  refine le_min ?_ ?_
  · rw [mul_one]
    exact probMono fun _ h => h.1
  refine le_trans (bucketUnion _ S
    (fun z y => H a y ∧ matched f k t g z y) (fun _ => probability (H a)*v)
    (by rintro y ⟨h,z,hz,e⟩;exact ⟨z,hz,h,e⟩) test) ?_
  rw [sum_const,nsmul_eq_mul,mul_left_comm]

theorem freshPositions (U F : Finset (Fin n)) (V : Finset Spot) (dis : Disjoint F U)
    (test : ∀ i∈F, ∀ z∈V, rateTest f k t g H i z (1/2048)) :
    let G := includeHits H (fun _ => anyHit f t g S k) U
    probability (fun b => history G b ∧ restricted f (Event.tapes k b) t g F V) ≤
      probability (history G) * freshCount F.card V.card := by
  intro G
  let R := fun (i : Fin n) (_ : Spot) => if i∈F then (1/2048:ℚ) else 1
  have paid (i : Fin n) (z : Spot) (hz : z∈V) : rateTest f k t g G i z (R i z) := by
    by_cases hi : i ∈ F
    · have e : G i=H i := unchanged (disjoint_left.mp dis hi)
      unfold rateTest
      rw [e,show R i z = 1/2048 by simp [R,hi]]
      exact test i hi z hz
    unfold rateTest
    rw [show R i z=1 by simp [R,hi],mul_one]
    exact probMono fun y h => h.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (fresh R V (T:=F) (by intro i hi z _;simp [R,hi])) (probNN _))
  unfold all
  rw [mul_sum]
  refine bucketUnion _ _ (fun a => history (held k f t g G (schedule a))) _ ?_
    (fun a _ => charges f k t g G R a paid)
  rintro b ⟨h,a,m⟩
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,fun z => (m z).1⟩,?_⟩
  intro i
  refine ⟨h i,?_⟩
  intro z hz
  obtain ⟨u,rfl,rfl⟩ := (scheduleIff a i z).mp hz
  exact (m u).2
#print axioms freshPositions
end SheetMass
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]


variable {S : Finset Spot} {f : FrameOf} {t : ℕ} {g : ℤ}

theorem separateOwners (D : Finset (Fin n)) (b : Bucket n)
    (u : Finset Spot) (sub : u ⊆ S) (paid : licensed f (Event.tapes k b) t g u) :
    ∃ O ⊆ D, ∃ V ⊆ S, u.card ≤ O.card + V.card ∧
      (∀ i∈O, anyHit f t g S k (b i)) ∧
      restricted f (Event.tapes k b) t g (univ \ D) V := by
  obtain ⟨a,ha⟩ := paid
  let old := univ.filter (fun z : ↥u => a z ∈ D)
  let fresh := univ.filter (fun z : ↥u => a z ∉ D)
  let out := fresh.image Subtype.val
  have inv (z : ↥out) : z.val ∈ u := by
    obtain ⟨q,_,e⟩ := mem_image.mp z.property
    rw [←e]
    exact q.property
  let link : ↥out ↪ ↥u := ⟨fun z => ⟨z.val,inv z⟩,
    fun x y e => Subtype.ext (congrArg (fun q : ↥u => q.val) e)⟩
  refine ⟨old.map a,?_,out,?_,?_,?_,link.trans a,?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hz).2
  · intro v hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    exact sub z.property
  · unfold out
    rw [card_map,card_image_of_injective _ Subtype.val_injective]
    have eq : old.card + fresh.card = u.card := by
      simpa [old,fresh] using (card_filter_add_card_filter_not (s:=univ) (fun z : ↥u => a z ∈ D))
    exact eq.ge
  · intro i hi
    obtain ⟨z,_,rfl⟩ := mem_map.mp hi
    exact ⟨z.val,sub z.property,ha z⟩
  intro z
  refine ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,ha (link z)⟩
  obtain ⟨q,hq,eq⟩ := mem_image.mp z.property
  have h : link z = q := Subtype.ext eq.symm
  change a (link z) ∉ D
  rw [h]
  exact (mem_filter.mp hq).2

theorem restrictSmaller {F : Finset (Fin n)} {u v : Finset Spot} {p : Tapes (Fin n)}
    (e : restricted f p t g F u) (h : v ⊆ u) : restricted f p t g F v := by
  obtain ⟨a,w⟩ := e
  let link : ↥v ↪ ↥u := ⟨fun z => ⟨z.val,h z.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun z : ↥u => z.val) eq)⟩
  exact ⟨link.trans a,fun z => w (link z)⟩
#print axioms separateOwners
end SheetMass
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]


variable (f : FrameOf) (t : ℕ) (g : ℤ) (H : Family n) (S : Finset Spot)
theorem ownerBound (D : Finset (Fin n)) (A : Bucket n → Prop)
    (base : ∀ b, A b → history H b) (d : ℕ)
    (hits : ∀ b, A b → ∃ u ⊆ S, d ≤ u.card ∧ licensed f (Event.tapes k b) t g u)
    (v : Fin n → ℚ)
    (test : ∀ i∈D, ∀ z∈S, rateTest f k t g H i z (v i))
    (unused : ∀ i∉D, ∀ z∈S, rateTest f k t g H i z (1/2048)) :
    probability A ≤ (∏ i ∈ D, (1 + 4 * min 1 (S.card * v i))) *
      GapEdges.Tilt.binomial S.card (fun r =>
        probability (history H) * freshCount (univ \ D).card r) / 5^d := by
  let P := fun (_ : Fin n) => anyHit f t g S k
  let F := univ \ D
  let B := fun O V b => history (includeHits H P O) b ∧
    restricted f (Event.tapes k b) t g F V
  have chooseSets (b : Bucket n) (ab : A b) :
      ∃ O V, O ⊆ D ∧ V ⊆ S ∧ d ≤ O.card + V.card ∧ B O V b := by
    obtain ⟨u,hu,du,w⟩ := hits b ab
    obtain ⟨O,ho,V,hv,c,a,r⟩ := separateOwners D b u hu w
    exact ⟨O,V,ho,hv,du.trans c,(fun i => ⟨base b ab i,a i⟩),r⟩
  choose! O V pick using chooseSets
  refine GapEdges.Tilt.envelope A D S O V d (fun b h =>
    ⟨(pick b h).1,(pick b h).2.1,(pick b h).2.2.1⟩) B ?_
    (fun i => min 1 (S.card * v i)) (fun r => probability (history H) * freshCount F.card r) ?_
  · intro b h U hu W hw
    obtain ⟨a,c⟩ := (pick b h).2.2.2
    exact ⟨fun i => ⟨(a i).1,fun m => (a i).2 (hu m)⟩,restrictSmaller c hw⟩
  intro U hu W hw
  have dis : Disjoint F U := disjoint_left.mpr fun i hi he => (mem_sdiff.mp hi).2 (hu he)
  have rate := freshPositions (k:=k) f t g H S U F W dis
    (fun i hi z hz => unused i (mem_sdiff.mp hi).2 z (hw hz))
  have up := historyHit U U (Subset.refl _) H P
    (fun i => min 1 (S.card * v i)) (fun i hi => cappedHit f t g H S i (v i) (test i (hu hi)))
  have paid : probability (history (includeHits H P U)) ≤
      probability (history H) * ∏ i ∈ U, (min 1 (S.card * v i)) := by
    refine le_trans (probMono ?_) up
    intro b h
    exact ⟨fun i => (h i).1, fun i hi => mem_filter.mpr ⟨hi,(h i).2 hi⟩⟩
  refine rate.trans ((mul_le_mul_of_nonneg_right paid
    (by unfold freshCount;positivity : 0 ≤ freshCount F.card W.card)).trans ?_)
  exact le_of_eq (by dsimp [F];ring)
#print axioms ownerBound
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
