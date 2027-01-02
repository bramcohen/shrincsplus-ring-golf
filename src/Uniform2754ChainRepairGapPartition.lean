import Uniform2754ChainRepairGapExtract
import Uniform2754ChainRepairGapShortMenu
import Uniform2754ChainRepairGapWord
import Uniform2754ChainRepairGapFail
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
section
variable {k : Fin 3} {n c : ℕ} {z : Core k} {x : Fin n → Core k} {q : Fin n → Choice}
def hitAt (b : Fin 11) (q : Fin n → Choice) (y : Row (Fin n) b) (i : Fin 4) :=
  ∃ j,vec b.val y.2 i < ((q j).run.atSlot i.val).bid (cap b.val) (vec b.val (y.1 j) i)

def ShortMask (b : Fin 11) (c : ℕ) (m : Mask) (q : Fin n → Choice) (y : Row (Fin n) b) :=
  ∀ i : Fin 4,i.val ≤ c → (hitAt b q y i ↔ i.val<c ∧ i∉m)

theorem shortDigit (b : Fin 11) (hc : c<4) (m : ∀ j,Short b.val c z (x j) (q j))
    (y : Row (Fin n) b) (r s : Ranks (Fin n)) (i : Fin 4) (t : i.val ≤ c) :
    covered (routeOf k z) (routeOf k ∘ x) (clamp (b.val+1) (put b y r) s) (4*b.val+i.val) ↔
    hitAt b q y i := by
  let d : Fin n → Fin (radix b.val) → Draw := fun j a => ⟨routeOf k (x j),digitAt b.val a⟩
  have u (j : Fin n) :
      offer d (routeOf k z) (4*b.val) (fun _ => cap b.val) j (y.1 j) i =
        ((q j).run.atSlot i.val).bid (cap b.val) (vec b.val (y.1 j) i) := by
    rw [offered,←shortSlot (m j) hc _ t]
    rfl
  have h := Paths.bounded b.val y.2 (4*b.val+i.val)
  simp only [covered,Direct,GoodSend,stripDigits,ordinaryAt _ _ b
    (show (4*b.val+i.val)/4=b.val by omega),clamp,put,Nat.lt_succ_self,if_true,Function.update_self,
    hitAt,←u]
  simp only [offer,d,vec,Visited,paths,Function.comp_apply]
  constructor
  · rintro (⟨j,w⟩|⟨j,w,e⟩)
    · exact ⟨j,by rw [if_pos w];omega⟩
    exact ⟨j,by split <;> omega⟩
  rintro ⟨j,e⟩
  split at e
  · exact Or.inl ⟨j,by assumption⟩
  split at e
  · exact Or.inr ⟨j,by assumption,by omega⟩
  omega
#print axioms shortDigit
end

section
variable {k : Fin 3} {n c : ℕ} {z : Core k} {x : Fin n → Core k}
    {g : Fin n → Status} {b : Fin 11} {e : Bool} {P : Occurrence}
    {y : Row (Fin n) b} {r : Ranks (Fin n)}

def fits (c : ℕ) (d : Mask) := ∀ i∈d,i.val<c

theorem roleTime {d : Mask} (l : Labeling (needMask e d) (Fin n))
    (h : fits c d) (a : Fin n) (i : Fin 4) (o : Bool)
    (m : role l a=some (i,o)) : i.val ≤ c := by
  unfold role at m
  split at m
  · rename_i u
    have v := (mem_filter.mp u.choose.1.property).2
    have t := congrArg Fin.val (congrArg Prod.fst (Option.some.inj m))
    change u.choose.1.val.val=i.val at t
    split at v
    · omega
    have w := h _ v
    simp only at w
    omega
  contradiction

abbrev ShortList (z : Core k) (b : Fin 11) (g : Fin n → Status) (e : Bool)
    (d : Mask) (l : Labeling (needMask e d) (Fin n)) :=
  Choices g (Event.width k) b.val (flipWord (routeOf k z) (4*b.val)) (role l)

theorem partialSelect (hc : c<4) (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    {A S : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    (u : ∀ a,Package (routeOf k) Prod.fst (routeOf k z) (S a) (A a) b.val (M a) (g a))
    (mem : ∀ a,x a ∈ S a) (prior : priorDuty z b.val e x)
    (v : fixedCell (4*b.val+c) (b.val+1) z (put b y r) P x ≠ 0) :
    ∃ d : Mask, fits c d ∧ ∃ l : Labeling (needMask e d) (Fin n),
      ∃ i : ShortList z b g e d l, ShortMask b c d (picked i) y ∧
        ∀ a,Short b.val c z (x a) (picked i a) := by
  obtain ⟨s,h⟩ := fixedStops hp v
  let C := fun j => covered (routeOf k z) (routeOf k ∘ x) (clamp (b.val+1) (put b y r) s) (4*b.val+j)
  let d := univ.filter (fun j : Fin 4 => j.val<c ∧ ¬C j.val)
  have fd : fits c d := fun _ m => (mem_filter.mp m).2.1
  have duty : Duties (routeOf k z) (4*b.val) (needMask e d) (routeOf k ∘ x) := by
    intro j hj
    have m := (mem_filter.mp hj).2
    split at m
    · rename_i eq;rw [eq,Nat.add_zero];exact prior m
    have ⟨l,f⟩ := (mem_filter.mp m).2
    simp only at l
    have t := (h.2 (4*b.val+(j.val-1)) (by omega)).resolve_left f
    rw [show 4*b.val+(j.val-1)+1=4*b.val+j.val by omega] at t
    exact ⟨by omega,t⟩
  obtain ⟨l,a⟩ := distribute duty
  have choice (j : Fin n) : ∃ i : Fin (offers (g j) (Event.width k) b.val
      (flipWord (routeOf k z) (4*b.val)) (role l j)).length,
      Short b.val c z (x j) ((offers (g j) (Event.width k) b.val
      (flipWord (routeOf k z) (4*b.val)) (role l j)).get i) := by
    obtain ⟨q,m,u⟩ := shortMenu (u j) b.isLt hc (mem j) (roleTime l fd j) (a j)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact ⟨i,u⟩
  choose i m using choice
  refine ⟨d,fd,l,i,?_,m⟩
  intro t lt
  rw [←shortDigit b hc (q:=picked i) m y r s t lt]
  change C t.val ↔ _
  by_cases eq : t.val=c
  · have no : ¬C c := h.1
    simp [eq,no]
  simp [d,show t.val<c by omega]
#print axioms partialSelect
end

section
variable {k : Fin 3} {n b c : ℕ} {z x : Core k} {r : Choice}

def admits (c : ℕ) (r : Choice) := r.shape=.dark ∨
  (r.shape.first ≤ c ∧ ((r.shape.atSlot 3).live=true ∨ r.shape.finalBit ≤ c+1))

theorem admitShort (s : Short b c z x r) : admits c r := by
  unfold Short at s
  split at s
  · exact Or.inl (by assumption)
  refine Or.inr ⟨s.1,?_⟩
  have h := s.2
  split at h
  · exact Or.inl (by assumption)
  exact Or.inr h.1

theorem shortPos (u b c : ℕ) (g : Status) (m : Bool) (q : Choice) :
    0 ≤ shortCost u b c g m q := by
  have := costPos g u b m q
  unfold shortCost
  split_ifs <;> positivity

def branchFee (u b c : ℕ) (g : Fin n → Status) (q : Fin n → Choice) :=
    ∏ a,shortCost u b c (g a) (mark4 q a) (q a)

theorem branchPos (u b c : ℕ) (g : Fin n → Status) (q : Fin n → Choice) :
    0 ≤ branchFee u b c g q := prod_nonneg (fun _ _ => shortPos ..)
#print axioms branchPos
end

variable {k : Fin 3} {n c : ℕ} {b : Fin 11} {z : Core k} {g : Fin n → Status} {e : Bool}

abbrev Cases (z : Core k) (b : Fin 11) (g : Fin n → Status) (e : Bool) :=
  Σ d : Mask, Σ l : Labeling (needMask e d) (Fin n), ShortList z b g e d l

def selected (v : Cases z b g e) := picked v.2.2

def allowed (c : ℕ) (v : Cases z b g e) (y : Row (Fin n) b) :=
  fits c v.1 ∧ ShortMask b c v.1 (selected v) y ∧ ∀ a,admits c (selected v a)

def priorCell (c : ℕ) (z : Core k) (e : Bool) (b : Fin 11)
    (r : Ranks (Fin n)) (y : Row (Fin n) b) (P : Occurrence) (x : Fin n → Core k) :=
    Masks.ind (priorDuty z b.val e x) * fixedCell (4*b.val+c) (b.val+1) z (put b y r) P x

def localSet (c : ℕ) (v : Cases z b g e) (S : Fin n → Finset (Core k)) (a : Fin n) :=
  (S a).filter fun x => Short b.val c z x (selected v a)

theorem partialPartition (hc : c<4) {P : Occurrence}
    (hp : ∀ a x,P k n a x → deepAt (4*b.val+c) k n a x)
    {A S : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    (u : ∀ a,Package (routeOf k) Prod.fst (routeOf k z) (S a) (A a) b.val (M a) (g a))
    (e : Bool) (y : Row (Fin n) b) (r : Ranks (Fin n)) :
    ∑ x ∈ Fintype.piFinset S,priorCell c z e b r y P x ≤
      ∑ v ∈ univ.filter (fun v : Cases z b g e => allowed c v y),
      ∑ x ∈ Fintype.piFinset (localSet c v S),
        fixedCell (4*b.val+c) (b.val+1) z (put b y r) P x := by
  let F := fixedCell (4*b.val+c) (b.val+1) z (put b y r) P
  have nn (x) : 0 ≤ F x := enteredPos _ _ (resamplePos P z) .. 
  let J := univ.filter (fun v : Cases z b g e => allowed c v y)
  let G (v : Cases z b g e) (x : Fin n → Core k) :=
    if x∈Fintype.piFinset (localSet c v S) then F x else 0
  have pos (v x) : 0 ≤ G v x := by unfold G;split;exact nn _;exact le_rfl
  have step (x) (h : x ∈ Fintype.piFinset S) :
      priorCell c z e b r y P x ≤ ∑ v∈J,G v x := by
    change Masks.ind _ * F x ≤ _
    by_cases h₁ : priorDuty z b.val e x
    · rw [Masks.ind,if_pos h₁,one_mul]
      by_cases h₂ : F x=0
      · exact h₂.le.trans (sum_nonneg fun _ _ => pos ..)
      obtain ⟨d,fd,l,i,m,s⟩ := partialSelect hc hp u (Fintype.mem_piFinset.mp h) h₁ h₂
      let v : Cases z b g e := ⟨d,l,i⟩
      have inc : x ∈ Fintype.piFinset (localSet c v S) :=
        Fintype.mem_piFinset.mpr fun a => mem_filter.mpr ⟨Fintype.mem_piFinset.mp h a,s a⟩
      have mem : v ∈ J := mem_filter.mpr ⟨mem_univ _,fd,m,fun a => admitShort (s a)⟩
      exact (le_of_eq (show F x=G v x from (if_pos inc).symm)).trans
        (single_le_sum (f:=fun v => G v x) (fun _ _ => pos ..) mem)
    rw [Masks.ind,if_neg h₁,zero_mul]
    exact sum_nonneg fun _ _ => pos ..
  refine (sum_le_sum step).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  unfold G
  rw [←sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => nn _)
#print axioms partialPartition
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
