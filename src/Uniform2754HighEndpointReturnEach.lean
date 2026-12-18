import Uniform2754HighEndpointReturnTable
/-! (RD) closed for a population: Population.upperAlias supplies `eachR` (each return tile charged
its review alias weight), and returnBoundTable turns it into the review's c = 1, 2 terms. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000

variable {n j : ℕ} {k : Fin 3} {x : Ticket} (v : Population k n j x)

theorem Population.unitNN (a : Fin n) : 0 ≤ v.unit a := by
  unfold Population.unit Population.base datedRate
  have : (0:ℚ) ≤ degreeScale k.val (j+1) := le_trans (by norm_num) (le_max_left ..)
  split_ifs <;> positivity

/-- The second mark of a returning key. -/
def second (xs : List (Cover.Mark (Fin n))) (a : Fin n) : Cover.Mark (Fin n) :=
  if h : returns xs a then h.choose else heads xs a

theorem secondSpec {xs : List (Cover.Mark (Fin n))} {a : Fin n} (h : returns xs a) :
    second xs a ∈ xs ∧ (second xs a).key = a ∧ (heads xs a).i < (second xs a).i := by
  unfold second
  rw [dif_pos h]
  obtain ⟨m,k,l⟩ := h.choose_spec
  exact ⟨m,k,l⟩

theorem retImage {f : FrameOf} {p : Tapes (Fin n)} {t : ℕ} {xs : List (Cover.Mark (Fin n))}
    (e : Cover.Complete f p t 11 xs) :
    retTiles xs = (repeatedSet xs).image (fun a => Cover.forget (second xs a)) := by
  ext τ
  constructor
  · intro hτ
    have hτ' := hτ
    unfold retTiles at hτ'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hτ')
    have hz' := List.mem_filter.mp hz
    have nh : z ≠ heads xs z.key := by simpa using hz'.2
    have ha := owns hz'.1
    rcases atMostTwo e le_rfl z.key ha z hz'.1 rfl with d|⟨ret,ten,_⟩
    · exact absurd d nh
    refine mem_image.mpr ⟨z.key,mem_filter.mpr ⟨ha,ret⟩,?_⟩
    obtain ⟨sm,sk,sl⟩ := secondSpec ret
    rcases atMostTwo e le_rfl z.key ha (second xs z.key) sm sk with d|⟨_,ten₂,_⟩
    · rw [d] at sl; exact absurd sl (lt_irrefl _)
    have u := (Cover.Band.Trail.after _ e _ sm).1.2
    have w := (Cover.Band.Trail.after _ e _ hz'.1).1.2
    rw [sk, ten₂] at u
    rw [ten] at w
    have sx := Cover.sameTime u w le_rfl
    show ((second xs z.key).i, (second xs z.key).x) = (z.i, z.x)
    rw [ten₂, ten, sx]
  · intro hτ
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hτ
    have ret := (mem_filter.mp ha).2
    obtain ⟨sm,sk,sl⟩ := secondSpec ret
    refine (inRet e sm).mpr ?_
    intro q
    rw [sk] at q
    rw [← q] at sl
    exact lt_irrefl _ sl

/-- `eachR` for a population: Population.upperAlias with S the returning keys. -/
theorem Population.eachR {b : Bucket n} {xs : List (Cover.Mark (Fin n))}
    (last : j+11 ≤ 46) (hb : history v.H b) (e : realization k x j 11 b xs) :
    probability (fun a => history v.H a ∧ shape k (Event.path k x) j xs a) ≤
      probability (history v.H) * sizeFactor xs.length * (∏ a ∈ owners xs, v.unit a) *
        ∏ τ ∈ retTiles xs, aliasWeight τ.2 := by
  have up := v.upperAlias le_rfl last hb e xs (fun _ h => h) (repeatedSet xs) (filter_subset _ _)
    (second xs) (fun a ha => ⟨(secondSpec (mem_filter.mp ha).2).1,(secondSpec (mem_filter.mp ha).2).2.1⟩)
    (fun a ha => (secondSpec (mem_filter.mp ha).2).2.2)
  refine up.trans (le_of_eq ?_)
  congr 1
  rw [retImage e, prod_image]
  · rfl
  intro a ha c hc q
  have sa := secondSpec (mem_filter.mp ha).2
  have sc := secondSpec (mem_filter.mp hc).2
  have eq := tileInj e sa.1 sc.1 q
  rw [← sa.2.1, ← sc.2.1, eq]

/-- **(RD) for a population**: the class-8 return part at size m (2 ≤ m < 79) is at most the
review's c = 1, 2 terms with Q = P(history) · sizeFactor m. -/
theorem Population.returnPart (last : j+11 ≤ 46) (m : ℕ) (hm2 : 2 ≤ m) (hm : m < 79) :
    probability (bySizeR k x j 11 m (history v.H)) ≤
      ∑ c ∈ Icc 1 2, (probability (history v.H) * sizeFactor m) *
        orderedCost univ v.unit (m - c) *
          ((_root_.Uniform2754.EndCovers.coeff c (m - c) : ℚ) / 1024^c) := by
  have Qnn : 0 ≤ probability (history v.H) * sizeFactor m :=
    mul_nonneg (probNN _) (by unfold sizeFactor; split <;> norm_num)
  apply returnBoundTable k x _ Qnn (history v.H) v.unit v.unitNN hm2 hm
  intro b xs hb e len
  have := v.eachR last hb e
  rw [len] at this
  exact this

#print axioms Population.returnPart
end
#print axioms Population.unitNN
#print axioms secondSpec
#print axioms retImage
#print axioms Population.eachR
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
