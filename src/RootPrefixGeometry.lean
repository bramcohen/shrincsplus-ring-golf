import RootGate
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

abbrev Path := Fin 64 × ((r : Fin 14) → L r.castSucc)
abbrev Word := Fin 255
abbrev Tape := Fin 14 → Word
abbrev Matrix (q : ℕ) := Fin 14 → Fin q → Word

def pack (p : Path) (w : Tape) : Front := (p.1,p.2,w)
def tag (p : Path) (w : Tape) := attach (pack p w) (0,0)
def perm : Path × Tape ≃ Front where
  toFun x := pack x.1 x.2
  invFun x := ((x.1,x.2.1),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {q : ℕ}
def affix (P : Fin q → Path) (M : Matrix q) := fun n => pack (P n) (fun s => M s n)
def routeSplit (q : ℕ) : (Fin q → Path) × Matrix q ≃ (Fin q → Front) where
  toFun x := affix x.1 x.2
  invFun x := (fun n => ((x n).1,(x n).2.1),fun s n => (x n).2.2 s)
  left_inv _ := rfl
  right_inv _ := rfl
def sites (P : Fin q → Path) (M : Matrix q) := history (affix P M) (fun _ => (0,0))

variable (U : ℕ) (p : Path) (w z : Tape)
theorem sameTrace (r x d : ℕ) :
    through U (tag p w) r x d = through U (tag p z) r x d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [through,through,ih]; rfl

theorem sameRoot (r : ℕ) : ownerAt U (tag p w) r = ownerAt U (tag p z) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [ownerAt,ownerAt,ih,sameTrace U p w z]

theorem samePos (r d : ℕ) : pos U (tag p w) r d = pos U (tag p z) r d := by
  unfold pos
  rw [sameRoot U p w z,sameTrace U p w z]
theorem sameSib (r d : ℕ) : RootPrice.sib U (tag p w) r d = RootPrice.sib U (tag p z) r d := by
  unfold RootPrice.sib
  rw [samePos U p w z]
  rfl

def digit (s : Fin 14) (a : Word) (d : ℕ) := (digitsOf s a).getD d 0
theorem read (s : Fin 14) (d : ℕ) : (tag p w).digit s d = digit s (w s) d := by
  have e : (tag p w).wd s.castSucc = w s := by simp only [tag,attach,Fin.snoc_castSucc]; rfl
  simp only [Choice.digit,Choice.digits,dif_pos (show s.val < 15 by omega)]
  rw [show (tag p w).wd ⟨s.val,by omega⟩ = w s from e]
  rfl

variable (P : Fin q → Path) (M N : Matrix q)
theorem geometry {r d x : ℕ} (h : Known U (sites P M) r d x) :
    Known U (sites P N) r d x := by
  induction h with
  | seen v =>
    obtain ⟨_,⟨n,rfl⟩,e⟩ := v
    exact .seen ⟨_,⟨n,rfl⟩,(samePos U (P n) (fun s => N s n) (fun s => M s n) _ _).trans e⟩
  | lower lt _ ih => exact .lower lt ih
  | merge lt le _ ih =>
    refine .merge lt le fun b hb h0 => ih b hb ?_
    rintro ⟨_,⟨n,rfl⟩,e,_⟩
    exact h0 ⟨_,⟨n,rfl⟩,(sameSib U (P n) (fun s => N s n) (fun s => M s n) _ _).trans e,
      Nat.zero_le _⟩

def endpoint (p : Path) (r d : ℕ) := RootPrice.sib U (tag p 0) r d
def clear (r d : ℕ) := Known U (sites P 0) r (d+1) (endpoint U p r d)
def localPass (s : Fin 14) (m : Fin q → Word) (a : Word) :=
  ∀ r < 14, code U r = s.val → ∀ d < width U r,
    clear U p P r d ∨ ∃ n, endpoint U (P n) r d = endpoint U p r d ∧ digit s a d ≤ digit s (m n) d

theorem passesBySlot :
    body U (affix P M) (fun _ => (0,0)) (tag p w) ↔
      ∀ s, localPass U p P s (M s) (w s) := by
  constructor
  · intro h s r hr he d hd
    have l := h r hr d hd
    rw [sameSib U p w 0,he,read] at l
    rcases l with ⟨_,⟨n,rfl⟩,e,v⟩|k
    · right
      refine ⟨n, (sameSib U (P n) 0 (fun s => M s n) _ _).trans e,?_⟩
      change digit s (w s) d ≤ (tag (P n) (fun t => M t n)).digit (code U r) d at v
      rw [he,read] at v
      exact v
    · exact .inl (geometry U P M 0 k)
  · intro h r hr d hd
    let s : Fin 14 := ⟨code U r,early U hr⟩
    rw [sameSib U p w 0,read p w s d]
    rcases h s r hr rfl d hd with k|⟨n,e,v⟩
    · exact .inr (geometry U P 0 M k)
    · left
      refine ⟨_,⟨n,rfl⟩,(sameSib U (P n) (fun s => M s n) 0 _ _).trans e,?_⟩
      change digit s (w s) d ≤ (tag (P n) (fun t => M t n)).digit s d
      rw [read]
      exact v

variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (j : Fin 512)
def coeff (p : Path) : ℚ :=
  if home i (pack p 0) = j then scale * ((slot (layer i) : ℚ)/Zm) else 0
def passBit (s : Fin 14) (m : Fin q → Word) (a : Word) : ℚ :=
  if localPass U p P s m a then 1 else 0

theorem factor :
    preScore i (affix B R) j (pack p w) =
      coeff i j p * ∏ s, passBit (16*2^layer i) p B s (R s) (w s) := by
  have hh : home i (pack p w) = home i (pack p 0) :=
    Fin.ext (congrArg (fun x : ℕ => x%512) (sameRoot (16*2^layer i) p w 0 14))
  have e : pre i (affix B R) (pack p w) ↔
      ∀ s, localPass (16*2^layer i) p B s (R s) (w s) := passesBySlot _ p w B R
  unfold preScore coeff
  rw [hh,e]
  by_cases h : ∀ s, localPass (16*2^layer i) p B s (R s) (w s)
  · simp [passBit,h]
  · obtain ⟨s,hs⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ s) (show passBit (16*2^layer i) p B s (R s) (w s) = 0 from if_neg hs)]
    simp [h]
#print axioms factor
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
