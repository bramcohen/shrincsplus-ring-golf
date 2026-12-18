import Uniform2754ChainWarmProofTraceLagHornerSupport
namespace WarmCore.Intake.Light.Lag.Horner
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

theorem seenC (k i g F G c m n word : ℕ)
    (hc : c ≤ n) (hm : m≤1) (he : m ≤ c) :
    (⟨k,i,g,c,F,G,m⟩,mass word (c-m) m) ∈ entriesC k i g F G n word := by
  apply List.mem_flatMap.mpr
  refine ⟨c-m,List.mem_range.mpr (by omega),?_⟩
  interval_cases m
  · simp
  · simp [show c-1+1=c by omega]

def seen (V : Lines) (g c G m : ℕ) :=
  mass (partOf G (V.getD (g-G) (0,0))) (c-m) m

theorem seenG (k i F g c G m n : ℕ) (V : Lines)
    (hgc : g+c≤n) (hG : G≤1) (hg : G≤g) (hm : m≤1) (he : m≤c)
    (hn : seen V g c G m ≠ 0) :
    (⟨k,i,g,c,F,G,m⟩,seen V g c G m) ∈ entriesG k i F n V := by
  have hv : g-G<V.length := by
    by_contra! h
    simp [seen,List.getD,List.getElem?_eq_none h,partOf,mass,Nat.shiftRight_eq_div_pow] at hn
  apply List.mem_flatMap.mpr
  refine ⟨g-G,List.mem_range.mpr hv,?_⟩
  apply List.mem_append.mpr
  interval_cases G
  · left
    simpa [seen,partOf] using (seenC k i g F 0 c m (n-g) (V.getD g (0,0)).1 (by omega) hm he)
  · right
    rw [if_pos (show g-1<n by omega),show g-1+1=g by omega]
    exact seenC _ _ _ _ _ _ _ _ _ (by omega) hm he

theorem entries_cover (q k : ℕ) (D : Deck) :
    cohort q k (restore D) ⊆ entries q k D := by
  rintro ⟨⟨k',i,g,c,F,G,m⟩,v⟩ hz
  obtain ⟨rfl,hig,hF,hG,hm,hF',hG',hm',rfl,hn⟩ := cohort_mem hz
  dsimp only at hig hF hG hm hF' hG' hm'
  change seen (partOf F (D.getD (i-F) ([],[]))) g c G m ≠ 0 at hn
  have hd : i-F<D.length := by
    by_contra! h
    simp [seen,List.getD,List.getElem?_eq_none h,partOf,mass,Nat.shiftRight_eq_div_pow] at hn
  apply List.mem_flatMap.mpr
  refine ⟨i-F,List.mem_range.mpr hd,?_⟩
  apply List.mem_append.mpr
  interval_cases F
  · left
    exact seenG _ _ _ _ _ _ _ _ _ (by dsimp only; omega) hG' hG hm' hm hn
  · right
    rw [show i-1+1=i by omega]
    exact seenG _ _ _ _ _ _ _ _ _ (by dsimp only; omega) hG' hG hm' hm hn

theorem entries_upper (q k : ℕ) (D : Deck) (f : Point × ℕ → ℕ) :
    ((cohort q k (restore D)).map f).sum ≤ ((entries q k D).map f).sum := by
  have sub := (distinctCohort _ _ _).subperm (entries_cover q k D)
  obtain ⟨L,hp,hs⟩ := List.subperm_iff.mp sub
  rw [←(hp.map f).sum_eq]
  exact (hs.map f).sum_le_sum (fun _ _ => Nat.zero_le _)

#print axioms entries_upper
