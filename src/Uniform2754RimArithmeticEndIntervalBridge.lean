import Uniform2754RimArithmeticFusionStage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- Read exactly the triangular input. Values outside the triangle may be arbitrary. -/
def shelf (n w : ℕ) (T : Moments) : Shelf := fun v j =>
  source (2^w) n (fun i => Cap.project n T v i j)

theorem shelf_ready (n w : ℕ) (T : Moments) :
    Ready n w (shelf n w T) (Cap.project n T) :=
  fun _ _ _ => source_ok _ _ _

abbrev Need := ℕ → ℕ → Prop
abbrev Values := ℕ → ℕ → ℤ

/-- Chunks and safety checks are common to the requested rows at this source.
Actual pages may be substituted by equality with the canonical shelf. -/
def Table (n w A : ℕ) (T : Moments) (hs : List ℕ) (u : Cut)
    (need : Need) (result : Values) : Prop :=
  ∃ chunks : List Adaptive.Support,
    Adaptive.Covers hs u chunks.flatten ∧
    (∀ L ∈ chunks, L.all (allowed n w A (shelf n w T)) = true) ∧
    ∀ c h, c+h ≤ n → need c h → ∃ answers : Adaptive.Support → ℤ,
      (∀ L ∈ chunks, (L.map (value n w A (shelf n w T) c h)).sum = answers L) ∧
      (chunks.map answers).sum = result c h

theorem table_ok {n w A : ℕ} {T : Moments} {hs : List ℕ} {u : Cut}
    {need : Need} {result : Values} (cert : Table n w A T hs u need result)
    (sym : ∀ v i j, i+j ≤ n → T v.swap i j = T v i j)
    (c h : ℕ) (hc : c+h ≤ n) (req : need c h) :
    Cap.block n hs A T u c h = result c h := by
  obtain ⟨chunks,cover,good,all⟩ := cert
  obtain ⟨answers,ha,hb⟩ := all c h hc req
  have sy (v : Cut) (i j : ℕ) (hij : i+j ≤ n) :
      Cap.project n T v.swap i j = Cap.project n T v i j := by
    simp only [Cap.project,if_pos hij,sym v i j hij]
  rw [←Cap.block_project n hs A T u c h hc]
  exact (stage chunks cover (shelf_ready n w T) sy good hc answers ha).trans hb

/-- Only eight different ascending later cuts are active. -/
structure Deployment (n wL wE : ℕ) (need : Need) (L : Cap.Grid) (out : Values) : Prop where
  late : ∀ a b, a ≤ b → Cap.Active (a,b) →
    Table n wL 56 (trim n) [5,4,3,2] (a,b) (fun _ _ => True) (Cap.lookup 3 n L (a,b))
  early : Table n wE 179 (Cap.lookup 3 n L) [9,8,7,6] (0,0) need out

private theorem guardSym (n : ℕ) (hn : n ≤ 78) (v : Cut) (i j : ℕ) (h : i+j ≤ n) :
    trim n v.swap i j = trim n v i j := by
  rw [trim_eq _ hn h,trim_eq _ hn h,Cap.guards_swap n hn v i j h]

private theorem gridSym (L : Cap.Grid) (n : ℕ) (v : Cut) (i j : ℕ) :
    Cap.lookup 3 n L v.swap i j = Cap.lookup 3 n L v i j := by
  simp only [Cap.lookup,Prod.fst_swap,Prod.snd_swap,min_comm v.2 v.1,max_comm v.2 v.1]

theorem deployed {n wL wE : ℕ} {need : Need} {L : Cap.Grid} {out : Values}
    (d : Deployment n wL wE need L out) (hn : n ≤ 78)
    (c h : ℕ) (hc : c+h ≤ n) (req : need c h) :
    Cap.numerator n c h = out c h := by
  have late (a b : ℕ) (hab : a ≤ b) (hv : Cap.Active (a,b))
      (i j : ℕ) (hij : i+j ≤ n) :
      Cap.lookup 3 n L (a,b) i j = Cap.later n (a,b) i j := by
    refine (table_ok (d.late a b hab hv) (guardSym n hn) i j hij trivial).symm.trans ?_
    exact Cap.block_congr n [5,4,3,2] 56 (trim n) (Cap.guards n) (a,b) i j hij
      (fun v r s hrs => trim_eq v hn (hrs.trans hij))
  have eq (v : Cut) (hv : Cap.Active v) (i j : ℕ) (hij : i+j ≤ n) :
      Cap.lookup 3 n L v i j = Cap.later n v i j := by
    rcases v with ⟨a,b⟩
    by_cases hab : a ≤ b
    · exact late a b hab hv i j hij
    have hw : Cap.Active (b,a) := ⟨⟨hv.1.2,hv.1.1⟩,by simp only; omega⟩
    exact (gridSym L n (a,b) i j).symm.trans ((late b a (by omega) hw i j hij).trans
      (Cap.later_swap n hn (a,b) i j hij))
  rw [←Cap.replace_active n _ eq c h hc]
  exact table_ok d.early (fun v i j _ => gridSym L n v i j) c h hc req

theorem deploy_scaled {n wL wE : ℕ} {need : Need} {L : Cap.Grid} {out : Values}
    (d : Deployment n wL wE need L out) (hn : n ≤ 78)
    (c h : ℕ) (hc : c+h ≤ n) (req : need c h) :
    numerator c h = (1020 * 32400^2)^(78-n) * out c h := by
  rw [Cap.numerator_eq n c h hc hn,deployed d hn c h hc req]

#print axioms deploy_scaled
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion
