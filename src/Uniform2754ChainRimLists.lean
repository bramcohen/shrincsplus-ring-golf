import Uniform2754ChainRimReach
import Uniform2754ChainRimDuplex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]

structure Order (D : Type) [Fintype D] [DecidableEq D] where
  list : List D
  unique : list.Nodup
  all : list.toFinset = univ

namespace Order
variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

def standard (D : Type) [Fintype D] [DecidableEq D] : Order D :=
  ⟨univ.toList,nodup_toList _,by simp⟩

theorem covers (L : Order D) (i : D) : i ∈ L.list := List.mem_toFinset.mp (by rw [L.all];simp)
theorem length (L : Order D) : L.list.length = Fintype.card D := by
  rw [←List.toFinset_card_of_nodup L.unique,L.all,card_univ]

def joint (L : Order D) (M : Order E) : Order (D ⊕ E) where
  list := L.list.map Sum.inl ++ M.list.map Sum.inr
  unique := List.nodup_append'.mpr ⟨L.unique.map Sum.inl_injective,M.unique.map Sum.inr_injective,by
    intro j h h'
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp at h'⟩
  all := by ext (i|j) <;> simp [L.covers,M.covers]

def reverse (L : Order D) : Order D :=
  ⟨L.list.reverse,List.nodup_reverse.mpr L.unique,by simp [L.all]⟩

theorem jointMap (L : Order D) (M : Order E) {X : Type} (f : D → X) (g : E → X) :
    (L.joint M).list.map (Sum.elim f g) = L.list.map f ++ M.list.map g := by
  simp [joint,Function.comp_def]
end Order

abbrev Cards := List (Finset Wide.Ticket)
def Shows (A : Chart) (cards : Cards) := ∃ L : Order A.D,L.list.map A.menu = cards

theorem bare : Shows Assignment.vacant [] :=
  ⟨⟨[],by simp,by ext i; exact nomatch i⟩,rfl⟩

theorem repeated (D : Type) [Fintype D] [DecidableEq D] (C : Finset Wide.Ticket) :
    Shows (Assignment.role D C) (List.replicate (Fintype.card D) C) := by
  let L := Order.standard D
  refine ⟨L,?_⟩
  change L.list.map (fun _ => C) = _
  rw [List.map_const',L.length]

theorem showPair {A B : Chart} {u v : Cards} (a : Shows A u) (b : Shows B v) :
    Shows (Assignment.prepend A B) (u++v) := by
  obtain ⟨L,rfl⟩ := a
  obtain ⟨M,rfl⟩ := b
  exact ⟨L.joint M,Order.jointMap L M A.menu B.menu⟩

def Stamped (a : Scored H) (ns : List ℕ) :=
  ∃ t,Tags a t ∧ ∃ L : Order a.D,L.list.map t = ns

theorem noStamp : Stamped (noneScored : Scored H) [] := by
  obtain ⟨t,h⟩ := noTags (H:=H)
  exact ⟨t,h,⟨[],by simp,by ext i; exact nomatch i⟩,rfl⟩

#print axioms showPair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


open Wide.History2754.Draws
theorem pushStamp {a : Scored H} (D : Type) [Fintype D] [DecidableEq D] (h : ℕ)
    {ns : List ℕ} (ok : Stamped a ns) :
    Stamped (pushScores D h a) (List.replicate (Fintype.card D) h ++ ns) := by
  obtain ⟨t,ht,L,rfl⟩ := ok
  let M := Order.standard D
  refine ⟨Sum.elim (fun _ => h) t,?_,M.joint L,?_⟩
  swap
  ·
    change ((M.joint L).list.map (Sum.elim (fun _ => h) t)) = _
    rw [Order.jointMap,List.map_const',M.length]
  intro v s
  change (D ⊕ a.D ↪ H) at v
  change (∀ i : D ⊕ a.D,
    a.apply (Assignment.separate v).2 (History2754.record s (univ.image (Assignment.separate v).1) h)
      (v i) = Sum.elim (fun _ => h) t i) ∧ _
  have aux := ht (Assignment.separate v).2 (History2754.record s (univ.image (Assignment.separate v).1) h)
  constructor
  · rintro (d|i)
    · have miss : v (.inl d) ∉ univ.image (Assignment.separate v).2 := by
        intro p
        obtain ⟨i,_,eq⟩ := mem_image.mp p
        have bad : Sum.inr i = Sum.inl d := v.injective eq
        contradiction
      rw [aux.2 _ miss,History2754.record,if_pos (show v (.inl d) ∈ univ.image (Assignment.separate v).1 from mem_image.mpr ⟨d,mem_univ _,rfl⟩)]
      rfl
    exact aux.1 i
  intro j hj
  have miss : j ∉ univ.image (Assignment.separate v).2 := by
    intro p
    obtain ⟨i,_,e⟩ := mem_image.mp p
    exact hj (mem_image.mpr ⟨.inr i,mem_univ _,e⟩)
  have miss' : j ∉ univ.image (Assignment.separate v).1 := by
    intro p
    obtain ⟨i,_,e⟩ := mem_image.mp p
    exact hj (mem_image.mpr ⟨.inl i,mem_univ _,e⟩)
  exact (aux.2 _ miss).trans (if_neg miss')


def scList (rule : ℕ → ℕ → Move) :
    ℕ → ℕ → ℕ → (List ℕ → ℚ) → ℚ
  | 0,_,_,g => g []
  | n+1,h,k,g =>
    if k=0 then g [] else
    match rule h k with
    | .stop => g []
    | .draw =>
      ∑ v ∈ levels.filter (fun j => 0 < j ∧ j ≤ h),((min v k : ℕ):ℚ)/k *
        scList rule n h (k-v) (fun d => g (v::d))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1),
          (if k ≤ m*h then g (List.replicate m h) else
           scList rule n (lower h) (k-m*h) (fun d => g (List.replicate m h ++ d)))
           / m.factorial
      else g []

def scoreListOutput : CallFold.Output (List ℕ) :=
  ⟨[], List.cons, List.replicate, fun m h xs => List.replicate m h ++ xs⟩

theorem scList_eq_callFold (rule : ℕ → ℕ → Move) (n h k : ℕ) (g : List ℕ → ℚ) :
    scList rule n h k g =
      CallFold.eval scoreListOutput (fun h => levels.filter (fun j => 0 < j ∧ j ≤ h))
        lower rule n h k g := by
  induction n generalizing h k g with
  | zero => rfl
  | succ n ih => simp only [scList, CallFold.eval, scoreListOutput, ih]

#print axioms scList_eq_callFold

theorem scores (rule : ℕ → ℕ → Move) (n h k : ℕ) (g : Scored H → ℚ) (f : List ℕ → ℚ)
    (le : ∀ a t,Stamped a t → g a ≤ f t) :
    scoreQuote rule n h k g ≤ scList rule n h k f := by
  rw [scoreQuote_eq_callFold, scList_eq_callFold]
  refine CallFold.compare scoreOutput scoreListOutput _ lower rule Stamped noStamp ?_ ?_ ?_ n h k g f le
  · intro v a t ht
    simpa [scoreOutput, scoreListOutput] using pushStamp Unit v ht
  · intro m h
    simpa [scoreOutput, scoreListOutput] using pushStamp (Fin m) h (noStamp (H:=H))
  · intro m h a t ht
    simpa [scoreOutput, scoreListOutput] using pushStamp (Fin m) h ht

#print axioms scores
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


open Wide.History2754.Draws

def stList (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) :
    ℕ → ℕ → ℕ → (Cards → ℚ) → ℚ
  | 0,_,_,g => g []
  | n+1,h,k,g =>
    if k=0 then g [] else
    match rule h k with
    | .stop => g []
    | .draw =>
      ∑ v ∈ Draws.live J C h,((min v k : ℕ):ℚ)/k *
        stList J C rule n h (k-v) (fun d => g (supportedAt J C v :: d))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1),
          (let A := List.replicate m (supportedAt J C h)
           if k ≤ m*h then g A else
           stList J C rule n (belowHeight J C h) (k-m*h) (fun d => g (A ++ d)))
           / m.factorial
      else g []

def cardListOutput (J : ℕ) (C : Finset Wide.Ticket) : CallFold.Output Cards :=
  ⟨[], fun v xs => supportedAt J C v :: xs,
    fun m h => List.replicate m (supportedAt J C h),
    fun m h xs => List.replicate m (supportedAt J C h) ++ xs⟩

theorem stList_eq_callFold (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (g : Cards → ℚ) :
    stList J C rule n h k g =
      CallFold.eval (cardListOutput J C) (Draws.live J C) (belowHeight J C) rule n h k g := by
  induction n generalizing h k g with
  | zero => rfl
  | succ n ih => simp only [stList, CallFold.eval, cardListOutput, ih]

#print axioms stList_eq_callFold

def Emits (X : Finset Wide.Ticket) (K : Scheme) (R : (Cards → ℚ) → ℚ) :=
  ∀ g f,(∀ a t,respects a X → Shows a t → g a ≤ f t) → K g ≤ R f

theorem stBound (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move) (n h k : ℕ) :
    Emits C (stages J C rule n h k) (stList J C rule n h k) := by
  intro g f le
  rw [stages_eq_callFold, stList_eq_callFold]
  have pushed (D : Type) [Fintype D] [DecidableEq D] (v : ℕ) :
      respects (Assignment.role D (supportedAt J C v)) C :=
    fun _ => filter_subset _ _
  have join {A B : Chart} (ha : respects A C) (hb : respects B C) :
      respects (Assignment.prepend A B) C := by
    rintro (i|i)
    · exact ha i
    · exact hb i
  refine CallFold.compare (stageOutput J C) (cardListOutput J C) (Draws.live J C)
    (belowHeight J C) rule (fun a t => respects a C ∧ Shows a t)
    ⟨respectsEmpty _, bare⟩ ?_ ?_ ?_ n h k g f (fun a t ht => le a t ht.1 ht.2)
  · intro v a t ht
    refine ⟨join (pushed Unit v) ht.1, ?_⟩
    simpa [stageOutput, cardListOutput] using showPair (repeated Unit (supportedAt J C v)) ht.2
  · intro m h
    exact ⟨pushed (Fin m) h, repeated (Fin m) (supportedAt J C h)⟩
  · intro m h a t ht
    refine ⟨join (pushed (Fin m) h) ht.1, ?_⟩
    simpa [stageOutput, cardListOutput] using showPair (repeated (Fin m) (supportedAt J C h)) ht.2

def stackList (J due : Fin 4 → ℕ) (rule : Fin 4 → ℕ → ℕ → Move) (n : ℕ) :
    List (Fin 4) → (Cards → ℚ) → ℚ
  | [],f => f []
  | d::ds,f => stList (J d) (catalogue d (J d)) (rule d) n
      (Draws.ceiling (J d) (catalogue d (J d))) (due d)
      (fun a => stackList J due rule n ds (fun b => f (a++b)))

theorem stackBound (J due : Fin 4 → ℕ) (rule : Fin 4 → ℕ → ℕ → Move) (n : ℕ)
    (ds : List (Fin 4)) :
    Emits (Assignment.offered J ds) (stackQuotes J due rule n ds) (stackList J due rule n ds) := by
  induction ds with
  | nil => exact fun g f le => le _ _ (respectsEmpty _) bare
  | cons d ds ih =>
    intro g f le
    rw [stackQuotes,stackList,Assignment.chain]
    refine stBound _ _ _ _ _ _ _ _ ?_
    intro a t ha ht
    refine ih _ _ ?_
    intro b u hb hu
    refine le _ _ ?_ (showPair ht hu)
    rw [Assignment.offered]
    rintro (i|i)
    · exact (ha i).trans subset_union_left
    exact (hb i).trans subset_union_right

#print axioms stackBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
