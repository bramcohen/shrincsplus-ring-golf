import Uniform2752InteriorJointScalar

/-! JointFloor2752. The least product and the zero-allowance test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
noncomputable section

variable {k : Fin 3} {q : ℕ} {S : Source k q} {c : Case}
    {u : Trace11} {g : ℕ → ℚ} {w : Weight}

def cells (q : ℕ) (u : Trace11) :=
  powersetCard u.1.2.2.1.val (univ : Finset (Fin q)) ×ˢ (univ : Finset Offsets)

def massAt (S : Source k q) (c : Case) (u : Trace11) (x : Finset (Fin q) × Offsets) :=
  normalized k (pairDraw S.family c u x)

def DarkOK (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ) :=
  ∀ x ∈ cells q u, allowance k q u g x.2 = 0 → massAt S c u x ≤ 0

def ratios (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ) :=
  insert (0 : ℚ) ((cells q u).image fun x => massAt S c u x / allowance k q u g x.2)

theorem hasZero (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ) :
    (ratios S c u g).Nonempty := ⟨0,mem_insert_self _ _⟩

def floorPrice (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ) :=
  (ratios S c u g).sup' (hasZero S c u g) id

theorem floorNonneg : 0 ≤ floorPrice S c u g :=
  le_sup' id (show 0 ∈ ratios S c u g from mem_insert_self _ _)

theorem floor_iff (hg : ∀ f, 0 ≤ g f) (p : ℚ) (hp : 0 ≤ p) :
    (∀ x ∈ cells q u, massAt S c u x ≤ allowance k q u g x.2 * p) ↔
      DarkOK S c u g ∧ floorPrice S c u g ≤ p := by
  constructor
  · intro test
    constructor
    · intro x hx h
      simpa [h] using test x hx
    · obtain ⟨r,hr,eq⟩ := exists_mem_eq_sup' (hasZero S c u g) id
      unfold floorPrice
      rw [eq]
      change r ≤ p
      rcases mem_insert.mp hr with e | hi
      · exact e.symm ▸ hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      rcases (allowancePos (k := k) (q := q) (u := u) hg x.2).eq_or_lt with h|h
      · simpa [← h] using hp
      exact (div_le_iff₀ h).mpr ((test x hx).trans_eq (mul_comm _ _))
  · rintro ⟨dark,lim⟩ x hx
    rcases (allowancePos (k := k) (q := q) (u := u) hg x.2).eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact dark x hx h.symm
    have mem : massAt S c u x / allowance k q u g x.2 ∈ ratios S c u g :=
      mem_insert_of_mem (mem_image_of_mem _ hx)
    have le : massAt S c u x / allowance k q u g x.2 ≤ floorPrice S c u g :=
      le_sup' id mem
    exact ((div_le_iff₀ h).mp (le.trans lim)).trans_eq (mul_comm _ _)

theorem quoteFloor (hg : ∀ f, 0 ≤ g f) :
    (∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)), Nonempty (Quoted S c u g w B)) ↔
      (∀ i, 0 ≤ rowPrice k q u g w i) ∧ DarkOK S c u g ∧
        floorPrice S c u g ≤ ∏ i, rowPrice k q u g w i := by
  rw [← scalar_iff hg]
  constructor
  · rintro ⟨nn,test⟩
    refine ⟨nn,(floor_iff hg _ (prod_nonneg fun i _ => nn i)).mp ?_⟩
    rintro ⟨initial,o⟩ hx
    exact test initial (mem_product.mp hx).1 o
  · rintro ⟨nn,ok⟩
    refine ⟨nn,fun initial hi o => ?_⟩
    exact (floor_iff hg _ (prod_nonneg fun i _ => nn i)).mpr ok
      (initial,o) (mem_product.mpr ⟨hi,mem_univ _⟩)

theorem lowerDate {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ} {p : Inputs}
    {v v' : Program State} {b : ℕ} {s : State}
    (le : ∀ x, 0 ≤ v'.w b s x ∧ v'.w b s x ≤ v.w b s x)
    (marking : v'.mark b s = v.mark b s)
    (date : PhysicalDate phys H p v addr b s) : PhysicalDate phys H p v' addr b s := by
  cases date with
  | inactive dead =>
    exact .inactive fun x => le_antisymm ((le x).2.trans_eq (dead x)) (le x).1
  | ordinary ad atB nd hf ord un src plain step up =>
    rw [← marking] at step
    exact .ordinary ad atB nd hf ord un src plain step (fun x => (le x).2.trans (up x))
  | first ad atB nd hf fst hc r0 cap steps up =>
    rw [← marking] at steps
    exact .first ad atB nd hf fst hc r0 cap steps (fun x => (le x).2.trans (up x))

#print axioms quoteFloor
#print axioms lowerDate
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
