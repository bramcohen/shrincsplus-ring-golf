import RootSizePlan
namespace Short2755.Primary.Trio
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
abbrev Phys := Fin 16 × ((r : Fin 14) → Terminal.L r.castSucc)
def variant (p : Phys) (u : Fin 4) : Path :=
  (⟨p.1.val + 16*u.val,by omega⟩,p.2)
def liftPath (p : Phys) := variant p 0
def relabel : Phys × Fin 4 ≃ Path where
  toFun x := variant x.1 x.2
  invFun p := ((⟨p.1.val%16,by omega⟩,p.2),⟨p.1.val/16,by omega⟩)
  left_inv x := by
    rcases x with ⟨⟨u,b⟩,a⟩
    simp [variant,Fin.ext_iff]
    <;> omega
  right_inv p := by
    rcases p with ⟨u,b⟩
    simp [variant,Fin.ext_iff]
    <;> omega
theorem card : Fintype.card Phys = 2^48 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_pi]
  simp only [Terminal.L,Fintype.card_fin]
  decide +kernel

variable {q : ℕ}
def localAt (U : ℕ) (p : Path) (B : Fin q → Path) (s : Fin 14) (m : Fin q → Word) (a : Word) :=
  ∀ r < 14, code U r = s.val → ∀ d < width U r,
    visit U (sites B 0) r (d+1) (endpoint U p r d) ∨
    (r=13 ∧ 1 ≤ d ∧ clear U p B r d) ∨
    ∃ n, endpoint U (B n) r d = endpoint U p r d ∧ digit s a d ≤ digit s (m n) d
def ratioAt (U : ℕ) (p : Path) (B : Fin q → Path) (s : Fin 14) (m : Fin q → Word) : ℚ :=
  umean Word (fun a => if localAt U p B s m a then 1 else 0)
theorem localOK {U : ℕ} {p : Path} {B : Fin q → Path} {s : Fin 14} {m : Fin q → Word} {a : Word}
    (h : localAt U p B s m a) : localPass U p B s m a := by
  intro r hr e d hd
  rcases h r hr e d hd with t | ⟨_,_,t⟩ | t
  · exact .inl (.seen t)
  · exact .inl t
  · exact .inr t

variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (p : Phys)
def dest := home i (pack (liftPath p) 0)
def cuts (s : Fin 14) := ratioAt (16*2^layer i) (liftPath p) B s (R s)
def direct := ActiveCert.size i / 2^48 * ∏ s, cuts i B R p s
def number := count i (affix B R) (dest i p)
def multiplier := tilt (direct i B R p * Cert.exactMean (number i B R p))
    ((direct i B R p)^2 * RootSize.second (number i B R p))
def trimmed := multiplier i B R p * direct i B R p
theorem limits (s : Fin 14) : 0 ≤ cuts i B R p s ∧ cuts i B R p s ≤ 1 := by
  exact ⟨umean_nonneg (fun _ => by split <;> norm_num),umean_le_one_of_ind _⟩
theorem directNN : 0 ≤ direct i B R p :=
  mul_nonneg (div_nonneg (ActiveCert.positive i) (by norm_num)) (prod_nonneg fun s _ => (limits i B R p s).1)
end
end Short2755.Primary.Trio
