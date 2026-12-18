import BlockDP
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local irreducible] lowPos other Rank.endpoint pos Rank.digit

def gratis (x : Phys) (v : Path) (r d : ℕ) :=
  pos 16 (tag v 0) r (d+1) = Rank.endpoint 16 (liftPath x) r d ∨
  (r=13 ∧ d=1 ∧ lowPos v%256=other x%256)
def sends (x : Phys) (v : Path) (r d : ℕ) :=
  Rank.endpoint 16 v r d = Rank.endpoint 16 (liftPath x) r d

def topDigit (s : Index) (d : ℕ) := univ.sup (fun a : Word => digit s a d + 1)
def power (x : Phys) (v : Path) (r d : ℕ) (s : Index) (w : Word) : ℕ :=
  if gratis x v r d then topDigit s d else if sends x v r d then digit s w d+1 else 0

theorem topOK (s : Index) (d : ℕ) (a : Word) : digit s a d < topDigit s d :=
  le_sup (f:=fun a : Word => digit s a d+1) (mem_univ a)

theorem powerTest (x : Phys) (v : Path) (r d : ℕ) (s : Index) (w a : Word) :
    digit s a d < power x v r d s w ↔
      gratis x v r d ∨ (sends x v r d ∧ digit s a d ≤ digit s w d) := by
  rw [power]
  by_cases g : gratis x v r d
  · simp only [g,true_or,iff_true]
    exact topOK s d a
  by_cases e : sends x v r d
  · simp [g,e]
  simp [g,e]

variable {q : ℕ} (x : Phys) (B : Fin q → Path)

theorem freeTest (r d : ℕ) (hd : d<width 16 r) :
    (visit 16 (sites B 0) r (d+1) (Rank.endpoint 16 (liftPath x) r d) ∨
      (r=13 ∧ 1 ≤ d ∧ clear 16 (liftPath x) B r d)) ↔ ∃ j, gratis x (B j) r d := by
  constructor
  · rintro (⟨_,⟨j,rfl⟩,h⟩|⟨rfl,p,h⟩)
    · exact ⟨j,.inl h⟩
    change d<3 at hd
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
    · obtain ⟨_,⟨j,rfl⟩,a⟩ := TrioRepair.projection.mp h
      refine ⟨j,.inr ⟨rfl,rfl,?_⟩⟩
      rw [lowPos,other]
      exact a
    · obtain ⟨_,⟨j,rfl⟩,a⟩ := TrioRepair.bottom h
      exact ⟨j,.inl a⟩
  · rintro ⟨j,h|⟨rfl,rfl,h⟩⟩
    · exact .inl ⟨_,⟨j,rfl⟩,h⟩
    · rw [lowPos,other] at h
      exact .inr ⟨rfl,le_rfl,TrioRepair.projection.mpr ⟨_,⟨j,rfl⟩,h⟩⟩

theorem maximum {J : Type} [Fintype J] (f : J → ℕ) (k : ℕ) :
    k < univ.sup f ↔ ∃ j, k < f j := by
  constructor
  · intro e
    by_contra! h
    exact (not_le.mpr e) (Finset.sup_le (fun j _ => h j))
  · rintro ⟨j,h⟩
    exact h.trans_le (le_sup (mem_univ j))

def row (s : Index) : ℕ := if s.val=1 then 2 else if s.val=2 then 1 else s.val

theorem atRow (s : Index) :
    row s < 14 ∧ code 16 (row s)=s.val ∧
    (∀ r<14, code 16 r=s.val → r=row s) ∧ width 16 (row s) ≤ 4 := by
  exact (by decide +kernel : ∀ t : Index,
    row t < 14 ∧ code 16 (row t)=t.val ∧
    (∀ r<14, code 16 r=t.val → r=row t) ∧ width 16 (row t) ≤ 4) s

abbrev Vec := Fin 4 → ℕ
def requirement (s : Index) (a : Word) : Vec :=
  fun d => if d.val < width 16 (row s) then digit s a d+1 else 0

def grant (v : Path) (s : Index) (w : Word) : Vec :=
  fun d => if d.val < width 16 (row s) then power x v (row s) d s w else 0

def vectorMax {J : Type} [Fintype J] (f : J → Vec) : Vec :=
  fun d => univ.sup fun j => f j d

theorem digitTest (s : Index) (w : Fin q → Word) (a : Word) :
    localAt 16 (liftPath x) B s w a ↔
      requirement s a ≤ vectorMax (fun j => grant x (B j) s (w j)) := by
  obtain ⟨hr,slot,uniq,small⟩ := atRow s
  constructor
  · intro h d
    simp only [requirement,vectorMax,grant]
    by_cases hd : d.val < width 16 (row s)
    · simp only [if_pos hd]
      apply (maximum _ _).mpr
      have u := or_assoc.mpr (h _ hr slot d.val hd)
      rw [freeTest x B _ _ hd] at u
      rcases u with ⟨j,f⟩|⟨j,t,b⟩
      · exact ⟨j,(powerTest _ _ _ _ _ _ _).mpr (.inl f)⟩
      · exact ⟨j,(powerTest _ _ _ _ _ _ _).mpr (.inr ⟨t,b⟩)⟩
    · rw [if_neg hd];exact Nat.zero_le _
  · intro h r k e d hd
    have eq := uniq r k e
    subst r
    have u := h ⟨d,by omega⟩
    simp only [requirement,vectorMax,grant,if_pos hd] at u
    obtain ⟨j,t⟩ := (maximum _ (digit s a d)).mp u
    apply or_assoc.mp
    rw [freeTest x B _ _ hd]
    rcases (powerTest _ _ _ _ _ _ _).mp t with f|⟨p,b⟩
    · exact .inl ⟨j,f⟩
    · exact .inr ⟨j,p,b⟩

#print axioms digitTest
end
end Short2755.Primary.Trio.Track.Block
