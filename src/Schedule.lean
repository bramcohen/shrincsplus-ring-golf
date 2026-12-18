import Count
open ContactCount Coupling LocalComparison
namespace ContactSchedule

abbrev Test := ℕ → ℕ → ℕ → List Bool → Prop

def holds (P : Test) (z : ℕ → ℕ) (i x : ℕ) : List ℕ → List Bool → Prop
  | [], _ => True
  | g :: gs, s => P i x g (s.take g) ∧ holds P z (i+g) (z (i+g)) gs (s.drop g)

abbrev Words (P : Test) (z : ℕ → ℕ) (i x : ℕ) (gs : List ℕ) :=
  {s : Bits gs.sum // holds P z i x gs s.val}

abbrev Block (P : Test) (i x g : ℕ) := {s : Bits g // P i x g s.val}

variable (P : Test) (t : ℕ → Bool) (z : ℕ → ℕ) (i x g : ℕ) (gs : List ℕ)

def split : Words P z i x (g :: gs) ≃
    Block P i x g × Words P z (i+g) (z (i+g)) gs where
  toFun w := by
    have h := w.property
    rw [holds] at h
    exact (⟨⟨w.val.val.take g,by simp [w.val.property]⟩,h.1⟩,
      ⟨⟨w.val.val.drop g,by simp [w.val.property]⟩,h.2⟩)
  invFun w := by
    refine ⟨⟨w.1.val.val ++ w.2.val.val,by simp [w.1.val.property,w.2.val.property]⟩,?_⟩
    rw [holds]
    simpa only [← w.1.val.property, List.take_left,List.drop_left] using
      And.intro w.1.property w.2.property
  left_inv w := Subtype.ext (Subtype.ext (List.take_append_drop g w.val.val))
  right_inv w := by
    apply Prod.ext <;> apply Subtype.ext <;> apply Subtype.ext
    · simpa only [w.1.val.property] using (List.take_left (l₁ := w.1.val.val) (l₂ := w.2.val.val))
    · simpa only [w.1.val.property] using (List.drop_left (l₁ := w.1.val.val) (l₂ := w.2.val.val))

theorem empty : Nat.card (Words P z i x []) = 1 := by
  let e : Words P z i x [] ≃ Bits 0 :=
    ⟨Subtype.val,fun w => ⟨w,trivial⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,bits_card,pow_zero]

def contact (z : ℕ → ℕ) : Test := fun i x g s => walk x s = z (i+g)
def agree (t : ℕ → Bool) (k : ℕ) : Test := fun i _ g s =>
  s.drop (g-min g k) = segment t (i+(g-min g k)) (min g k)

def count (k : ℕ) (ds : List ℕ) := (ds.map (fun d => 2^(d-min d k) : ℕ → ℕ)).prod
def gain (ds : List ℕ) := (ds.map (fun d => min d 11 - min d 9)).sum

theorem exact_count (k : ℕ) : Nat.card (Words (agree t k) z i x gs) = count k gs := by
  induction gs generalizing i x with
  | nil => rw [empty]; rfl
  | cons d ds ih =>
    rw [Nat.card_congr (split _ _ _ _ _ _),Nat.card_prod,ih]
    have e := freePrefix (Equiv.refl (Bits d)) (min d k) (min_le_left _ _)
      _ (segment_length t (i+(d-min d k)) (min d k))
    exact congrArg (· * count k ds) ((Nat.card_congr e).trans (bits_card _))

theorem ratio : 2^gain gs * count 11 gs = count 9 gs := by
  induction gs with
  | nil => rfl
  | cons d ds ih =>
    simp only [gain,count,List.map_cons,List.prod_cons,List.sum_cons] at *
    rw [pow_add,mul_mul_mul_comm,ih,← pow_add,show min d 11 - min d 9 + (d-min d 11) = d-min d 9 by omega]

variable (route : ∀ j, z (j+1) = (2*z j+(t j).toNat)%2049)
include route

theorem single (hx : x < 2049) :
    Nat.card (Meet z i x g) ≤ 2^(g-min g 11) := by
  let k := min g 11
  let f : Meet z i x g → Agree t z i x g k := fun s => ⟨s.val, by
    have m : walk x s.val.val = z (i+s.val.val.length) := by rw [s.val.property]; exact s.property
    have r := run t z route i x hx s.val.val m k (min_le_right _ _) (by rw [s.val.property]; exact min_le_left _ _)
    rw [s.val.property] at r
    exact r⟩
  have : Finite (Bits (g-k)) := Finite.of_equiv _ (Equiv.vectorEquivFin Bool (g-k)).symm
  have : Finite (Agree t z i x g k) :=
    Finite.of_equiv _ (freePrefix (fixedEquiv (predict z) t i x g) k (min_le_left _ _) _
      (segment_length t (i+(g-k)) k)).symm
  have b := Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun u : Agree t z i x g k => u.val) h))
  rw [agree_card t z i x k (min_le_left _ _)] at b
  exact b

theorem bound (hx : x < 2049) (hz : z i < 2049) :
    Nat.card (Words (contact z) z i x gs) ≤ count 11 gs := by
  induction gs generalizing i x with
  | nil => rw [empty]; exact le_rfl
  | cons d ds ih =>
    have h : z (i+d) < 2049 := by
      cases d with
      | zero => exact hz
      | succ d => rw [← Nat.add_assoc,route]; exact Nat.mod_lt _ (by decide)
    rw [Nat.card_congr (split _ _ _ _ _ _),Nat.card_prod]
    exact Nat.mul_le_mul (single t z i x d route hx) (ih _ _ h h)

theorem comparison (hx : x < 2049) (hz : z i < 2049) :
    2^gain gs * Nat.card (Words (contact z) z i x gs) ≤
      Nat.card (Words (agree t 9) z i x gs) := by
  rw [exact_count,← ratio]
  exact Nat.mul_le_mul_left _ (bound t z i x gs route hx hz)

omit route
open Divergence

/-- A short first interval needs a common starting state. All subsequent
intervals start at a prescribed meeting, so even a gap of zero is valid. -/
theorem suffix_iff (a c : ℕ) (s : List Bool) (len : s.length = g)
    (init : a = c ∨ 9 ≤ g) :
    endpoint 512 a s = endpoint 512 c (segment t i g) ↔ agree t 9 i a g s := by
  induction s generalizing i g a c with
  | nil =>
    subst g
    have h : a = c := init.resolve_right (by decide)
    subst a
    exact iff_of_true rfl rfl
  | cons b s ih =>
    by_cases h : g ≤ 9
    · have e : endpoint 512 a (b::s) = endpoint 512 c (b::s) := by
        rcases init with rfl|l
        · rfl
        · exact forget _ _ _ (by omega)
      rw [e]
      simp only [agree,min_eq_left h,Nat.sub_self,List.drop_zero,Nat.add_zero]
      exact ⟨leader c _ _ (by rw [len,segment_length]) (by omega),congrArg _⟩
    · rw [List.length_cons] at len
      subst g
      rw [Coupling.segment,endpoint_cons,endpoint_cons,ih (i+1) s.length _ _ rfl (Or.inr (by omega))]
      simp only [agree,min_eq_right (show 9 ≤ s.length by omega),
        min_eq_right (show 9 ≤ s.length+1 by omega),
        show s.length+1-9 = (s.length-9)+1 by omega,List.drop_succ_cons,
        show i+1+(s.length-9) = i+(s.length-9+1) by omega]

def contact512 (t : ℕ → Bool) (a : ℕ → ℕ) : Test := fun i x g s =>
  endpoint 512 x s = endpoint 512 (a i) (segment t i g)

/-- Take a to be the target state along the fixed target word. -/
theorem exact512 (a : ℕ → ℕ) (init : x = a i ∨ ∀ d ds, gs = d :: ds → 9 ≤ d) :
    Nat.card (Words (contact512 t a) a i x gs) = count 9 gs := by
  induction gs generalizing i x with
  | nil => rw [empty]; rfl
  | cons d ds ih =>
    have h : x = a i ∨ 9 ≤ d := init.imp_right (fun f => f d ds rfl)
    have eq : Block (contact512 t a) i x d = Block (agree t 9) i x d := by
      unfold Block
      congr 1
      funext s
      exact propext (suffix_iff t i d x (a i) s.val s.property h)
    rw [Nat.card_congr (split _ _ _ _ _ _),Nat.card_prod,eq,ih _ _ (Or.inl rfl)]
    have b := exact_count t a i x (d::ds) 9
    rw [Nat.card_congr (split _ _ _ _ _ _),Nat.card_prod,exact_count] at b
    exact b

include route in
theorem compare512 (hx : x < 2049) (hz : z i < 2049)
    (a : ℕ → ℕ) (y : ℕ) (init : y = a i ∨ ∀ d ds, gs = d :: ds → 9 ≤ d) :
    2^gain gs * Nat.card (Words (contact z) z i x gs) ≤
      Nat.card (Words (contact512 t a) a i y gs) := by
  rw [exact512 t i y gs a init,← ratio]
  exact Nat.mul_le_mul_left _ (bound t z i x gs route hx hz)

#print axioms compare512
#print axioms exact512
end ContactSchedule

namespace ContactSchedule

/-- Run a single helper through successive blocks without resetting its state. -/
def meetings (z : ℕ → ℕ) (i x : ℕ) : List ℕ → List Bool → Prop
  | [], _ => True
  | g :: gs, s => walk x (s.take g) = z (i+g) ∧
      meetings z (i+g) (walk x (s.take g)) gs (s.drop g)

theorem meetings_iff (z : ℕ → ℕ) (i x : ℕ) (gs : List ℕ) (s : List Bool) :
    meetings z i x gs s ↔ holds (contact z) z i x gs s := by
  induction gs generalizing i x s with
  | nil => rfl
  | cons g gs ih =>
    rw [meetings,holds,contact]
    apply and_congr_right
    intro h
    rw [h]
    exact ih _ _ _

end ContactSchedule
