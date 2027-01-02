import Alias29PinAllFlat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8900
section
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
def spare (U : Finset H) (r : H → Run) (s : Finset H) :=
  U.filter fun j => r j=.dark ∧ j ∉ s
variable {t : Whole H}
theorem markedIff (ok : t.fits g) (j : H) :
    j ∈ spare t.used t.run t.team ↔ (t.marks j).isSome=true := by
  simp only [spare,Whole.used,mem_filter,mem_univ,true_and,Whole.active]
  constructor
  · rintro ⟨e,d,h⟩
    rw [d] at e
    exact (e.resolve_left (by decide)).resolve_right (fun z => h z.1)
  intro h
  have d : t.run j=.dark := by
    cases e : t.marks j with
    | none => rw [e] at h;contradiction
    | some k => exact ((ok.1 j).2.2 k e).1
  refine ⟨.inr (.inl h),d,?_⟩
  intro m
  rw [(ok.2 j m).1] at h
  contradiction
abbrev Index8 (n : Fin 8 → ℕ) := Σ i, Fin (n i)
def fromPattern (w : Path) {n : Fin 8 → ℕ} (p : Fin 8 → List Tile) (i : Index8 n) :=
  letter w i.1 ((p i.1).getD i.2.val (0,0))
theorem recoverPattern (w : Path) (l : Rows H) :
    fromPattern (n:=counts l) w (pattern l)=stamped w l := by
  funext i
  have h : i.2.val < (l i.1).length := i.2.isLt
  simp [fromPattern,pattern,stamped,item,List.getD,List.getElem?_eq_getElem,h,List.get_eq_getElem]
def injectSpare (B : Finset H) {n : Fin 8 → ℕ} (f : Index8 n ↪ ↥B) : Index8 n ↪ H :=
  f.trans (Function.Embedding.subtype _)
theorem identifyLabels {l : Rows H} {f : Slot l ↪ H} (ok : t.fits g)
    (eq : t.marks=labels f (stamped w l)) :
    let B := spare t.used t.run t.team
    B.card = ∑ i, counts l i ∧
    ∃ k : Index8 (counts l) ↪ ↥B, t.marks=labels (injectSpare B k) (fromPattern w (pattern l)) := by
  intro B
  have m (i : Slot l) : f i ∈ B := by
    rw [show B=spare t.used t.run t.team from rfl,markedIff ok,eq,labels,f.injective.extend_apply]
    rfl
  let k : Index8 (counts l) ↪ ↥B := ⟨fun i => ⟨f i,m i⟩,fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  refine ⟨?_,k,?_⟩
  · have z : Function.Surjective k := by
      intro j
      have h := (markedIff ok j.val).mp j.property
      by_cases q : ∃ i, f i=j.val
      · obtain ⟨i,e⟩ := q
        exact ⟨i,Subtype.ext e⟩
      rw [eq,labels,Function.extend_apply' _ _ _ q] at h
      contradiction
    have a := Fintype.card_congr (Equiv.ofBijective k ⟨k.injective,z⟩)
    simpa [Index8,Fintype.card_sigma] using a.symm
  rw [recoverPattern]
  exact eq
#print axioms identifyLabels
end

variable {H : Type} [Fintype H] [DecidableEq H]
def variants (n : Fin 8 → ℕ) := ∏ i, if n i=0 then 1 else endCount (n i)
def buildPlans (w : Path) (U : Finset H) (r : H → Run) (s : Finset H) (n : Fin 8 → ℕ) :=
  let B := spare U r s
  ((layouts n) ×ˢ (univ : Finset (Index8 n ↪ ↥B))).image fun k =>
    Whole.mk r (labels (injectSpare B k.2) (fromPattern w k.1)) s
theorem planCount (w : Path) (U : Finset H) (r : H → Run) (s : Finset H) (n : Fin 8 → ℕ)
    (e : (spare U r s).card=∑ i,n i) :
    (buildPlans w U r s n).card ≤ variants n * (spare U r s).card.factorial := by
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_embedding_eq,Fintype.card_coe]
  have h : Fintype.card (Index8 n)=(spare U r s).card := by simp [Index8,e,Fintype.card_sigma]
  rw [h,Nat.descFactorial_self]
  exact Nat.mul_le_mul_right _ (layoutBound n)
def shapes8 (R : Ranks H) (U : Finset H) (r : H → Run) (s : Finset H) :=
  (Fintype.piFinset (fun _ : Fin 8 => range ((spare U r s).card+1))).filter fun n =>
    (spare U r s).card=∑ i,n i ∧ (∀ i, n i=0 ↔ paid8 r R i)
def pack8 (w : Path) (R : Ranks H) (U : Finset H) (r : H → Run) (s : Finset H) :=
  (shapes8 R U r s).biUnion (buildPlans w U r s)
theorem bucketCount (w : Path) (R : Ranks H) (U : Finset H) (r : H → Run) (s : Finset H) :
    (pack8 w R U r s).card ≤
      (∑ n ∈ shapes8 R U r s, variants n) * (spare U r s).card.factorial := by
  rw [sum_mul]
  exact card_biUnion_le.trans (sum_le_sum fun n hn => planCount _ _ _ _ _ (mem_filter.mp hn).2.1)
theorem packMem {t : Whole H} {g : H → Status} {w : Path} {R : Ranks H}
    (e : t.possible w R g) : t ∈ pack8 w R t.used t.run t.team := by
  obtain ⟨v,_,_,l,f,lmem,pay,eq,_⟩ := e
  obtain ⟨b,k,y⟩ := identifyLabels v eq
  apply mem_biUnion.mpr
  refine ⟨counts l,mem_filter.mpr ⟨?_,b,pay⟩,?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    rw [mem_range,b]
    exact Nat.lt_succ_of_le (single_le_sum (f:=counts l) (fun _ _ => Nat.zero_le _) (mem_univ i))
  exact mem_image.mpr ⟨(pattern l,k),mem_product.mpr ⟨lmem,mem_univ _⟩,by
    change Whole.mk t.run _ t.team=t
    rw [←y]⟩
#print axioms packMem
#print axioms bucketCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
