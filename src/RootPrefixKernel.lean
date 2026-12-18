import RootPrefixMoments
import Expand
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def physical (U : ℕ) : ℕ → ℕ
  | 0 => if U=16 then 0 else 3
  | 1 => 2
  | 2 => if U=16 then 1 else 0
  | 3 => if U=16 then 3 else 1
  | n+4 => n+4

theorem inverse (U r : ℕ) :
    physical U (code U r) = r ∧ code U (physical U r) = r ∧
    (r < 14 → physical U r < 14) := by
  match r with
  | 0 | 1 | 2 | 3 => by_cases h : U = 16 <;> simp [code,physical,h]
  | n+4 => exact ⟨rfl,rfl,fun h => h⟩

variable (i : Fin 31) (B : Fin (load i) → Path) (s : Fin 14)
abbrev Depth (s : Fin 14) := Fin (roundL s)

def testAt (p : Path) (a : Word) (d : Depth s) (n : Fin (load i)) (w : Word) :=
  let U := 16*2^layer i
  let r := physical U s
  clear U p B r d ∨
   (endpoint U (B n) r d = endpoint U p r d ∧ digit s a d ≤ digit s w d)

theorem byDepth (p : Path) (a : Word) (m : Fin (load i) → Word) :
    localPass (16*2^layer i) p B s m a ↔
      ∀ d : Depth s, ∃ n, testAt i B s p a d n (m n) := by
  let U := 16*2^layer i
  have hr := (inverse U s).2.2 s.isLt
  have he := (inverse U s).2.1
  have hw : width U (physical U s) = roundL s := by unfold width; rw [he]
  have hn : ∀ t : Fin 31, 0 < load t := by decide +kernel
  constructor
  · intro h d
    rcases h _ hr he d (hw.symm ▸ d.isLt) with z|⟨n,e⟩
    · exact ⟨⟨0,hn i⟩,.inl z⟩
    · exact ⟨n,.inr e⟩
  · intro h r _ hsr d hd
    have e : r = physical U s := by rw [←hsr]; exact (inverse U r).1.symm
    subst r
    obtain ⟨n,x|x⟩ := h ⟨d,hw ▸ hd⟩
    · exact .inl x
    · exact .inr ⟨n,x⟩

variable {k : ℕ} (p : Fin k → Path) (a : Fin k → Word)
def miss (c : Fin k × Depth s) (n : Fin (load i)) (w : Word) : ℚ :=
  if testAt i B s (p c.1) (a c.1) c.2 n w then 0 else 1

def kernel :=
  (∑ u ∈ (univ : Finset (Fin k × Depth s)).powerset, (-1:ℚ)^u.card *
    ∏ n, ∑ w : Word, ∏ c ∈ u, miss i B s p a c n w) /
      (255:ℚ)^(load i)

theorem point (m : Fin (load i) → Word) :
    (∏ l, passBit (16*2^layer i) (p l) B s m (a l)) =
    ∏ c, (1 - ∏ n, miss i B s p a c n (m n)) := by
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl
  intro l _
  unfold passBit
  split
  next h =>
    symm
    apply prod_eq_one
    intro d _
    obtain ⟨n,hn⟩ := (byDepth i B s _ _ _).mp h d
    rw [prod_eq_zero (mem_univ n) (show miss i B s p a (l,d) n (m n) = 0 from if_pos hn),sub_zero]
  next h =>
    rw [byDepth] at h
    push Not at h
    obtain ⟨d,hd⟩ := h
    symm
    apply prod_eq_zero (mem_univ (l,d).2)
    rw [prod_eq_one (fun n _ => show miss i B s p a (l,d) n (m n) = 1 from if_neg (hd n)),sub_self]

theorem compact :
    umean (Fin (load i) → Word) (fun m => ∏ l, passBit (16*2^layer i) (p l) B s m (a l)) =
      kernel i B s p a := by
  unfold umean
  simp_rw [point]
  simpa [kernel,Word,Fintype.card_fun] using
    congrArg (fun x : ℚ => x / (255:ℚ)^load i)
      (ExactJoint.compress (miss i B s p a) (fun _ _ => 1))

theorem block :
    umean (Fin (load i) → Word) (fun m => ∏ l, fraction i B (p l) s m) =
        umean (Fin k → Word) (kernel i B s p) := by
  unfold fraction
  simp_rw [← product (fun l => passBit (16*2^layer i) (p l) B s _)]
  rw [commute]
  exact umean_congr (fun a => compact i B s p a)

theorem evalOne (x : Path) :
    one i B x s = umean (Fin 1 → Word) (kernel i B s (fun _ => x)) := by
  rw [← block]
  simp [one]

theorem evalTwo (x y : Path) :
    two i B x y s = umean (Fin 2 → Word) (kernel i B s ![x,y]) := by
  rw [← block]
  simp [two,Fin.prod_univ_two]
#print axioms evalOne
#print axioms evalTwo
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
