import Uniform2754ChainRepairPhysicalPartition
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Return.OrbitBill
variable {j h : ℕ}

theorem exactRoles (x : Ticket) (b : Bucket n) (both : HighSource.sides k x j b)
    (xs : List (Cover.Mark (Fin n))) (e : realization k x j h b xs)
    (short : h≤10) :
    ∃ f : Fin (xs.map Cover.forget).length ↪ Fin n,
      fixedRole k x j (xs.map Cover.forget) f b := by
  have inj : Function.Injective (fun j : Fin xs.length => (xs.get j).key) := by
    have u (i : Fin xs.length) := (Band.Trail.after _ e _ (List.get_mem xs i)).1
    have v (i : Fin xs.length) : (xs.get i).i≤9 := by
      have m : (xs.get i).i < h := (u i).1
      omega
    intro i l h'
    apply Band.inject e
    have a := (u i).2
    change (xs.get i).key = (xs.get l).key at h'
    rw [h'] at a
    obtain ⟨m,p⟩ := FrameOf.oneMark a (u l).2 (v i) (v l)
    change R h (xs.get i).i (xs.get i).x = R h (xs.get l).i (xs.get l).x
    rw [m,p]
  let c : Fin (xs.map Cover.forget).length ≃ Fin xs.length := finCongr (List.length_map _)
  let f : Fin xs.length ↪ Fin n := ⟨_,inj⟩
  refine ⟨c.toEmbedding.trans f,both,?_⟩
  intro i
  let z := xs.get (c i)
  have a : (xs.map Cover.forget).get i = Cover.forget z := by simp [List.get_eq_getElem,z,c]
  rw [a]
  exact (Cover.Band.Trail.after _ e _ (List.get_mem xs (c i))).1.2.2.2

def choices (h n : ℕ) (m : Fin 9) :=
  if m.val < 8 then templates h (m.val+3) else (Icc 11 n).biUnion (templates h)

theorem roleCost (hi : j<44) (m : Fin 9) (small : m.val < 8 ∨ 35 ≤ j) :
    piece k n j m ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ choices (span j) n m,roleQuote k y j n hi g) := by
  by_cases hm : m.val < 8
  · simp only [choices,if_pos hm]
    exact shortClass k n j _ _ hi m hm
  have hj : span j ≤ 10 := by unfold span;omega
  refine casesCost k n _ (fun _ => choices (span j) n m)
    (fun y g b => ∃ f : Fin g.length ↪ Fin n, fixedRole k y j g f b)
    (fun y => roleQuote k y j n hi) ?_ (fun y g _ => roleCeiling k y j hi g)
  intro y b e
  have len := (counted k n j _ (span_le j) y b _ e).2.2 (by omega)
  rw [selected,dif_pos e.1] at len
  obtain ⟨w,_,_⟩ := (physicalShapes k n j _ y b e.1 (span_le j)).choose_spec
  have key := Cover.enumerated w (span_le j)
  obtain ⟨f,hf⟩ := exactRoles y b (k:=k) (j:=j)
    ⟨e.1.1.2,fun t _ l => e.1.1.1.1 t l,e.1.1.1.2⟩ _ w hj
  have bound := Fintype.card_le_of_embedding f
  simp only [Fintype.card_fin,List.length_map] at bound
  refine ⟨_,?_,f,hf⟩
  rw [choices,if_neg hm,mem_biUnion]
  exact ⟨_,mem_Icc.mpr ⟨len,bound⟩,List.mem_toFinset.mpr key⟩
end Forest.Physical
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical

def reuse (q z : Tile) : Prop :=
  q.1=10 ∧ z.1<10 ∧ (z.2=0 ∨ z.2=size z.1)

def imageOf {m : ℕ} (r : Fin m → Fin m) := univ.image r

def coding (g : List Tile) (r : Fin g.length → Fin g.length) :=
  (∀ i,r (r i)=r i) ∧ (∀ i,r i=i ∨ reuse (g.get i) (g.get (r i))) ∧
  g.length ≤ (imageOf r).card + 2

def ref {m : ℕ} (r : Fin m → Fin m) (i : Fin m) : ↥(imageOf r) :=
  ⟨r i,mem_image_of_mem r (mem_univ i)⟩

theorem headsCoding {f : FrameOf} {p : Tapes (Fin n)} {t h : ℕ}
    {xs : List (Cover.Mark (Fin n))}
    (e : Complete f p t h xs) (hh : h≤11) :
    let g := xs.map Cover.forget
    let c : Fin g.length ≃ Fin xs.length := finCongr (List.length_map _)
    ∃ (r : Fin g.length → Fin g.length) (v : ↥(imageOf r) ↪ Fin n),
      coding g r ∧ ∀ i,v (ref r i)=(xs.get (c i)).key := by
  intro g c
  let w (i : Fin g.length) := xs.get (c i)
  have mem (i : Fin g.length) : w i ∈ xs := List.get_mem _ _
  have inj : Function.Injective w :=
    (List.nodup_iff_injective_get.mp
      (List.Nodup.of_map _ (Cover.Band.Trail.unique _ e))).comp c.injective
  have proj (i : Fin g.length) : g.get i = Cover.forget (w i) := by
    simp [List.get_eq_getElem,g,w,c]
  have has (i : Fin g.length) : ∃ j,w j=heads xs (w i).key := by
    obtain ⟨u,h⟩ := List.mem_iff_get.mp (headSpec _ (owns (mem i))).1
    exact ⟨c.symm u,by simpa [w] using h⟩
  choose r hr using has
  have key (i : Fin g.length) : (w (r i)).key=(w i).key := by
    rw [hr]
    exact (headSpec _ (owns (mem i))).2.1
  have idem (i : Fin g.length) : r (r i)=r i := by
    apply inj
    rw [hr (r i),key,hr i]
  have kept (i : ↥(imageOf r)) : r i.val=i.val := by
    obtain ⟨u,hu⟩ := i
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact idem j
  let v : ↥(imageOf r) ↪ Fin n := ⟨fun i => (w i.val).key,by
    intro i j he
    apply Subtype.ext
    apply inj
    have same (a : ↥(imageOf r)) : w a.val=heads xs (w a.val).key := by
      simpa [kept a] using hr a.val
    exact (same i).trans ((congrArg (heads xs) he).trans (same j).symm)⟩
  refine ⟨r,v,⟨idem,?_,?_⟩,key⟩
  · intro i
    by_cases u : r i = i
    · exact Or.inl u
    right
    have other : w i ≠ heads xs (w i).key := by
      intro h
      exact u (inj ((hr i).trans h.symm))
    obtain ⟨ret,a,b⟩ := (atMostTwo e hh _ (owns (mem i)) _ (mem i) rfl).resolve_left other
    rw [proj i,proj (r i),hr i]
    exact ⟨a,(returnInfo e hh _ ret).1,b⟩
  have sub : owners xs ⊆ (imageOf r).image (fun i => (w i).key) := by
    intro a ha
    obtain ⟨j,u⟩ := List.mem_iff_get.mp (headSpec a ha).1
    refine mem_image.mpr ⟨_,mem_image_of_mem r (mem_univ (c.symm j)),?_⟩
    rw [key]
    unfold w; rw [Equiv.apply_symm_apply,u]; exact (headSpec a ha).2.1
  refine (show g.length=xs.length from List.length_map _).le.trans ?_
  exact (twoExtra e hh).trans (Nat.add_le_add_right ((card_le_card sub).trans card_image_le) _)

end Forest.Physical
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
variable (k : Fin 3) {n : ℕ} (x : Ticket) (j : ℕ) (g : List Tile)
variable (r : Fin g.length → Fin g.length)

def constrained (v : ↥(imageOf r) ↪ Fin n) (b : Bucket n) :=
  HighSource.sides k x j b ∧ ∀ i,HighSource.occupied k x j (g.get i) (b (v (ref r i)))

theorem translate (v f : ↥(imageOf r) ↪ Fin n) :
    probability (constrained k x j g r v) ≤ probability (constrained k x j g r f) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f v f.injective v.injective
  have eq : probability (constrained k x j g r f) =
      probability (fun b => constrained k x j g r f (b ∘ σ)) := by
    unfold probability avg
    congr 1
    exact (Equiv.sum_comp (shiftBucket σ) (fun b => Masks.ind (constrained k x j g r f b))).symm
  rw [eq]
  apply probMono
  rintro b ⟨p,d⟩
  exact ⟨shiftSides k x j σ b p,fun i => by rw [Function.comp_apply,hσ];exact d i⟩

def codeRule (hi : j<44) (v : ↥(imageOf r) ↪ Fin n) : Rule (constrained k x j g r v) :=
  ((firstRule k n x j hi).both (suffixRule k n x j)).both
    ((Rule.every univ.toList (fun i b => HighSource.occupied k x j (g.get i) (b (v (ref r i))))
      (fun i => atLabel (v (ref r i)) (HighSource.occupied k x j (g.get i)))).applyIff (by simp))

def inject (u : (imageOf r).card ≤ n) : ↥(imageOf r) ↪ Fin n :=
  (imageOf r).equivFin.toEmbedding.trans (Fin.castLEEmb u)

def codeFee (n : ℕ) (hi : j<44) :=
  if h : (imageOf r).card ≤ n then
    (n.descFactorial (imageOf r).card : ℚ) * priceBoxes (codeRule k x j g r hi (inject g r h)).yes
  else 0

theorem fixedFee (n : ℕ) (hi : j<44) :
    probability (fun b : Bucket n => ∃ v,constrained k x j g r v b) ≤
      codeFee k x j g r n hi := by
  unfold codeFee
  split
  next h =>
    let f := inject g r h
    refine le_trans (bucketUnion _ univ (constrained k x j g r)
      (fun _ => probability (constrained k x j g r f)) (fun _ ⟨v,a⟩ => ⟨v,mem_univ _,a⟩)
      (fun v _ => translate k x j g r v f)) ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,
      Fintype.card_fin,Fintype.card_coe,(codeRule k x j g r hi f).pass.total]
  next h =>
    have none (v : ↥(imageOf r) ↪ Fin n) : False :=
      h (by simpa using Fintype.card_le_of_embedding v)
    have no (b : Bucket n) : ¬ ∃ v,constrained k x j g r v b := fun a => none a.choose
    simp [probability,Masks.ind,no,avgConst]

end Forest.Physical
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Return.OrbitBill
variable {j : ℕ}

def aliases (g : List Tile) := univ.filter (coding g)

def named (k : Fin 3) (n j : ℕ) (y : Ticket) (g : List Tile) (b : Bucket n) :=
  ∃ r∈aliases g, ∃ v,constrained k y j g r v b

def nameFee (k : Fin 3) (n j : ℕ) (hi : j<44) (y : Ticket) (g : List Tile) :=
  ∑ r∈aliases g,codeFee k y j g r n hi

theorem nameBound (k : Fin 3) (n j : ℕ) (hi : j<44) (y : Ticket) (g : List Tile) :
    probability (named k n j y g) ≤ nameFee k n j hi y g :=
  bucketUnion _ (aliases g)
    (fun r b => ∃ v,constrained k y j g r v b)
    (fun r => codeFee k y j g r n hi)
    (fun _ a => a) (fun r _ => fixedFee k y j g r n hi)

theorem extract {h : ℕ} (hh : h ≤ 11) {y : Ticket} {b : Bucket n}
    (both : HighSource.sides k y j b) {xs : List (Cover.Mark (Fin n))}
    (w : realization k y j h b xs) :
    named k n j y (xs.map Cover.forget) b := by
  obtain ⟨r,v,u,l⟩ := headsCoding w hh
  refine ⟨r,mem_filter.mpr ⟨mem_univ _,u⟩,v,both,?_⟩
  intro i
  rw [l i]
  let c : Fin (xs.map Cover.forget).length ≃ Fin xs.length := finCongr (List.length_map _)
  have eq : (xs.map Cover.forget).get i = Cover.forget (xs.get (c i)) := by
    simp [List.get_eq_getElem,c]
  rw [eq]
  exact (Cover.Band.Trail.after _ w _ (List.get_mem xs (c i))).1.2.2.2

def lastNames (h n : ℕ) := (Icc 11 (n+2)).biUnion (templates h)

theorem restCost (hi : j<44) :
    piece k n j 8 ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ lastNames (span j) n,nameFee k n j hi y g) := by
  refine casesCost k n _ (fun _ => lastNames (span j) n)
    (named k n j) (nameFee k n j hi) ?_ (fun y g _ => nameBound k n j hi y g)
  intro y b e
  have len := (counted k n j _ (span_le j) y b _ e).2.2 (by decide)
  rw [selected,dif_pos e.1] at len
  obtain ⟨w,_,_⟩ := (physicalShapes k n j _ y b e.1 (span_le j)).choose_spec
  refine ⟨_,?_,extract (span_le j) ⟨e.1.1.2,fun t _ l => e.1.1.1.1 t l,e.1.1.1.2⟩ w⟩
  exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨len,atMostLoad w (span_le j)⟩,
    List.mem_toFinset.mpr (Cover.enumerated w (span_le j))⟩

end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
