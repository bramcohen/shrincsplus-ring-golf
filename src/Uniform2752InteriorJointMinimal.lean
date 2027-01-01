import Uniform2752InteriorJointOrbit
import Uniform2752InteriorJointDark

/-! JointMinimal2752. A selected guard helper must have a private supply. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.GuardMask Contacts.Masks PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000

variable {H : Type} [Fintype H] [DecidableEq H]

theorem privateSupply (a : H → End) (b : End) (C : List H) (g : Guard a b)
    (x : H) (hx : x ∈ guardMin a b C) :
    ∃ i, supplies (a x) b i ∧ (∀ y ∈ C, ¬ supplies (a y) b i) ∧
      ∀ y ∈ guardMin a b C, y ≠ x → ¬ supplies (a y) b i := by
  let G := guardMin a b C
  have valid := (guardMin_card a b (C := C) g).1
  obtain ⟨_,least⟩ := guardMin_spec a b ⟨_,valid⟩
  obtain ⟨out,full⟩ := (mem_filter.mp valid).2
  have missing : ¬ ∀ i : Fin 4, ∃ y ∈ C ++ (G.erase x).toList, supplies (a y) b i := by
    intro all
    have sub : G.erase x ∈ guardSets a b C :=
      mem_filter.mpr ⟨mem_univ _,fun y hy => out y (mem_erase.mp hy).2,
        (union_eq_15 a b _).mpr all⟩
    exact (card_erase_lt_of_mem hx).not_ge (least _ sub)
  obtain ⟨i,miss⟩ := not_forall.mp missing
  have cent : ∀ y ∈ C, ¬ supplies (a y) b i :=
    fun y hy yes => miss ⟨y,List.mem_append_left _ hy,yes⟩
  have rest : ∀ y ∈ G, y ≠ x → ¬ supplies (a y) b i := fun y hy ne yes =>
    miss ⟨y,List.mem_append_right _ (mem_toList.mpr (mem_erase.mpr ⟨ne,hy⟩)),yes⟩
  refine ⟨i,?_,cent,rest⟩
  obtain ⟨y,mem,yes⟩ := (union_eq_15 a b _).mp full i
  rcases List.mem_append.mp mem with left|right
  · exact (cent y left yes).elim
  have eq : y = x := Classical.byContradiction fun ne => rest y (mem_toList.mp right) ne yes
  exact eq ▸ yes

theorem enumerateGuard (a : H → End) (b : End) (C : List H) (x : InjTuple 4 H)
    (paid : orderMass (guardMin a b C) x ≠ 0) (y : H) :
    y ∈ guardMin a b C ↔ ∃ i, x.2.1 i = y := by
  have data : x.1.val = (guardMin a b C).card ∧ ∀ i, x.2.1 i ∈ guardMin a b C := by
    by_contra no
    exact paid (by rw [orderMass,if_neg no])
  have eq : x.toList.toFinset = guardMin a b C := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ht)
      exact data.2 i
    · rw [List.toFinset_card_of_nodup x.nodup,InjTuple.toList,List.length_ofFn,data.1]
  rw [← eq,List.mem_toFinset,InjTuple.toList,List.mem_ofFn]

def Viable (n : ℕ) (o : Offsets) : Prop :=
  ∃ (t : Column) (C : List Column) (w : Fin o.1.val → Column),
    C.length = n ∧
    (∀ i : Fin 4, (∃ y ∈ C, supplies (realize 0 y) (realize 0 t) i) ∨
      ∃ j, supplies (realize (distance6 (o.2 j)) (w j)) (realize 0 t) i) ∧
    ∀ j, ∃ i : Fin 4, supplies (realize (distance6 (o.2 j)) (w j)) (realize 0 t) i ∧
      (∀ y ∈ C, ¬supplies (realize 0 y) (realize 0 t) i) ∧
      ∀ l, l ≠ j → ¬supplies (realize (distance6 (o.2 l)) (w l)) (realize 0 t) i

variable {k : Fin 3} {q : ℕ} {c : Case} {u : Trace11} {S : Source k q}
  {w : Weight} {g : ℕ → ℚ}

theorem supplyMove (k : Fin 3) (r x : Ticket) (d : Fin 2049)
    (eq : endPos k r + d = endPos k x) (i : Fin 4) :
    supplies (realize d (actualColumn k x)) (realize 0 (actualColumn k r)) i ↔
      supplies (Event.terminal k x) (Event.terminal k r) i := by
  have h := congrArg (fun v : ℕ => v.testBit i.val) (maskMove k r x d eq)
  simp only [endMask,testBit_mask] at h
  exact ⟨fun yes => of_decide_eq_true (h.symm.trans (decide_eq_true yes)),
    fun yes => of_decide_eq_true (h.trans (decide_eq_true yes))⟩

theorem viableMass (S : Source k q) {x : Desc k q} {a : Bucket q} {r : Ticket}
    (nz : S.family.mass x a r ≠ 0) :
    Viable (finalState (trace c x)).2.2.1.val (pairOf (offsets k) x a r).2 := by
  let C := (centersAt k a r 44).toList
  let A := Event.terminal k ∘ a
  let b := Event.terminal k r
  let f := x.guardPerm.2.1
  let col := fun y => actualColumn k (a y)
  obtain ⟨guard,paid⟩ := Source.paidOrder nz
  have enumeration := enumerateGuard A b C x.guardPerm paid
  have central (y : Fin q) (hy : y ∈ C) (i : Fin 4) :
      supplies (realize 0 (col y)) (realize 0 (actualColumn k r)) i ↔ supplies (A y) b i := by
    have eq : endPos k (a y) = endPos k r := Fin.ext (mem_filter.mp (mem_toList.mp hy)).2
    exact supplyMove k r (a y) 0 ((add_zero _).trans eq.symm) i
  have outer (j : Fin x.guardPerm.1.val) (i : Fin 4) :
      supplies (realize (distance6 (offsets k a r (f j))) (col (f j)))
        (realize 0 (actualColumn k r)) i ↔ supplies (A (f j)) b i := by
    have mem : f j ∈ x.guardPerm.toList := List.mem_ofFn.mpr ⟨j,rfl⟩
    exact supplyMove k r (a (f j)) _ (Source.supportedOffset nz _ mem) i
  refine ⟨actualColumn k r,C.map col,fun j => col (f j),?_,?_,?_⟩
  · rw [List.length_map,(support_fields nz c).2.2]
    unfold finalState
    rw [(trace_vertex _ c (Fin.last 11)).2.2]
    change (centersAt k a r 44).toList.length = (centersAt k a r 44).card
    simp
  · intro i
    have full := (mem_filter.mp (guardMin_card A b (C := C) guard).1).2.2
    obtain ⟨y,hy,yes⟩ := (union_eq_15 A b _).mp full i
    rcases List.mem_append.mp hy with left|right
    · exact Or.inl ⟨col y,List.mem_map.mpr ⟨y,left,rfl⟩,(central y left i).mpr yes⟩
    obtain ⟨j,rfl⟩ := (enumeration y).mp (mem_toList.mp right)
    exact Or.inr ⟨j,(outer j i).mpr yes⟩
  · intro j
    obtain ⟨i,yes,cent,other⟩ := privateSupply A b C guard (f j)
      ((enumeration _).mpr ⟨j,rfl⟩)
    refine ⟨i,(outer j i).mpr yes,?_,?_⟩
    · intro y hy val
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      exact cent p hp ((central p hp i).mp val)
    · intro l ne val
      exact other (f l) ((enumeration _).mpr ⟨l,rfl⟩)
        (fun e => ne (x.guardPerm.2.2 e)) ((outer l i).mp val)

def MinimalTests (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ) (w : Weight) : Prop :=
  (∀ i, 0 ≤ rowPrice k q u g w i) ∧
  ∀ initial ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)), ∀ d : Pattern,
    let o := repAt (finalState u).2.2.1.val d
    Viable (finalState u).2.2.1.val o →
      normalized k (pairDraw S.family c u (initial,o)) ≤
        allowance k q u g o * ∏ i, rowPrice k q u g w i

theorem nonviableZero (S : Source k q) (c : Case) (u : Trace11)
    (initial : Finset (Fin q)) (o : Offsets) (bad : ¬ Viable (finalState u).2.2.1.val o) :
    normalized k (pairDraw S.family c u (initial,o)) = 0 := by
  have zero : ∀ a r, pairDraw S.family c u (initial,o) a r = 0 := by
    intro a r
    unfold pairDraw
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨mem,pair⟩ := mem_filter.mp hx
    obtain ⟨member,nz⟩ := mem_filter.mp mem
    have h := viableMass (c := c) S nz
    rw [(mem_filter.mp member).2,pair] at h
    exact (bad h).elim
  simp only [normalized,avg,zero,sum_const_zero,zero_div,zero_mul]

theorem viable_iff (hg : ∀ f, 0 ≤ g f) :
    MinimalTests S c u g w ↔ ScalarQuote S c u g w := by
  rw [orbit_iff hg]
  constructor
  · rintro ⟨nn,tests⟩
    refine ⟨nn,fun initial hi d => ?_⟩
    let n := (finalState u).2.2.1.val
    by_cases h : Viable n (repAt n d)
    · exact tests initial hi d h
    dsimp only
    rw [nonviableZero S c u initial _ h]
    exact mul_nonneg (allowancePos hg _) (prod_nonneg fun i _ => nn i)
  · rintro ⟨nn,tests⟩
    exact ⟨nn,fun initial hi d _ => tests initial hi d⟩

#print axioms privateSupply
#print axioms enumerateGuard
#print axioms supplyMove
#print axioms viableMass
#print axioms nonviableZero
#print axioms viable_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
