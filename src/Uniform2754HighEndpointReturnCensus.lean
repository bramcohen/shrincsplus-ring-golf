import Uniform2754HighSourceOwners
import Uniform2754HighEndpointReach
import Uniform2754HighEndpointReturnRoutes
import Uniform2754HighEndpointReturnKeys
/-! The return census of one height-11 realization: the return tiles (tiles of non-head marks),
the head keys in order (`strip`) are exactly the owners without repetition, and every return
copies the first or the last head key according to the side of its level-10 landing. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
variable {H : Type} [DecidableEq H] {xs : List (Cover.Mark H)} {f : FrameOf} {p : Tapes H} {t : ℕ}

def retTiles (xs : List (Cover.Mark H)) : Finset Cover.Tile :=
  ((xs.filter (fun z => decide (z ≠ heads xs z.key))).map Cover.forget).toFinset

theorem tilesNodup (e : Cover.Complete f p t 11 xs) : (xs.map Cover.forget).Nodup :=
  Cover.routes_nodup (Cover.enumerated e le_rfl)

theorem tileInj (e : Cover.Complete f p t 11 xs) {z w : Cover.Mark H} (hz : z ∈ xs) (hw : w ∈ xs)
    (q : Cover.forget z = Cover.forget w) : z = w :=
  List.inj_on_of_nodup_map (tilesNodup e) hz hw q

theorem inRet (e : Cover.Complete f p t 11 xs) {z : Cover.Mark H} (hz : z ∈ xs) :
    Cover.forget z ∈ retTiles xs ↔ z ≠ heads xs z.key := by
  unfold retTiles
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨w,hw,q⟩
    have hw' := List.mem_filter.mp hw
    rw [tileInj e hw'.1 hz q] at hw'
    simpa using hw'.2
  · intro h
    exact ⟨z,List.mem_filter.mpr ⟨hz,by simpa using h⟩,rfl⟩

theorem headNotRet (e : Cover.Complete f p t 11 xs) (a : H) (ha : a ∈ owners xs) :
    Cover.forget (heads xs a) ∉ retTiles xs := by
  obtain ⟨hm,hk,_⟩ := headSpec a ha
  intro q
  apply (inRet e hm).mp q
  rw [hk]

theorem stripMem (e : Cover.Complete f p t 11 xs) (a : H) :
    a ∈ Cover.strip (retTiles xs) xs ↔ a ∈ owners xs := by
  unfold Cover.strip
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact owns (List.mem_filter.mp hz).1
  · intro h
    obtain ⟨hm,hk,_⟩ := headSpec a h
    exact List.mem_map.mpr ⟨heads xs a,List.mem_filter.mpr ⟨hm,by
      simpa using headNotRet e a h⟩,hk⟩

theorem isHead (e : Cover.Complete f p t 11 xs) {z : Cover.Mark H} (hz : z ∈ xs)
    (n : Cover.forget z ∉ retTiles xs) : z = heads xs z.key := by
  by_contra c
  exact n ((inRet e hz).mpr c)

theorem stripNodup (e : Cover.Complete f p t 11 xs) :
    (Cover.strip (retTiles xs) xs).Nodup := by
  unfold Cover.strip
  have d : (xs.filter (fun z => decide (Cover.forget z ∉ retTiles xs))).Nodup :=
    ((tilesNodup e).of_map _).filter _
  refine d.map_on ?_
  intro z hz w hw q
  have hz' := List.mem_filter.mp hz
  have hw' := List.mem_filter.mp hw
  rw [isHead e hz'.1 (by simpa using hz'.2), isHead e hw'.1 (by simpa using hw'.2), q]

theorem stripCard (e : Cover.Complete f p t 11 xs) :
    (owners xs).card = (Cover.strip (retTiles xs) xs).length := by
  have : (Cover.strip (retTiles xs) xs).toFinset = owners xs := by
    ext a; rw [List.mem_toFinset]; exact stripMem e a
  rw [← this, List.toFinset_card_of_nodup (stripNodup e)]

theorem retCard (e : Cover.Complete f p t 11 xs) :
    (retTiles xs).card + (owners xs).card = xs.length := by
  have d : ((xs.filter (fun z => decide (z ≠ heads xs z.key))).map Cover.forget).Nodup :=
    (tilesNodup e).sublist (List.Sublist.map _ List.filter_sublist)
  have hR : (retTiles xs).card = (xs.filter (fun z => decide (z ≠ heads xs z.key))).length := by
    unfold retTiles
    rw [List.toFinset_card_of_nodup d, List.length_map]
  have eq : xs.filter (fun z => decide (Cover.forget z ∉ retTiles xs)) =
      xs.filter (fun z => !decide (z ≠ heads xs z.key)) := by
    apply List.filter_congr
    intro z hz
    have i := inRet e hz
    rcases em (z = heads xs z.key) with c|c
    · have n : Cover.forget z ∉ retTiles xs := fun q => (i.mp q) c
      rw [decide_eq_true n, decide_eq_false (not_not.mpr c)]
      rfl
    · have y : Cover.forget z ∈ retTiles xs := i.mpr c
      rw [decide_eq_false (not_not.mpr y), decide_eq_true c]
      rfl
  rw [stripCard e, hR]
  unfold Cover.strip
  rw [List.length_map, eq, ← List.length_eq_length_filter_add]

theorem retLevel (e : Cover.Complete f p t 11 xs) {τ : Cover.Tile} (h : τ ∈ retTiles xs) :
    τ.1 = 10 := by
  unfold retTiles at h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have hz' := List.mem_filter.mp hz
  have nh : z ≠ heads xs z.key := by simpa using hz'.2
  rcases atMostTwo e le_rfl z.key (owns hz'.1) z hz'.1 rfl with d|⟨_,ten,_⟩
  · exact absurd d nh
  · exact ten

/-- Every return copies the first head key (landing right of 512) or the last (left of 512). -/
theorem followsRet (e : Cover.Complete f p t 11 xs) :
    Cover.follows (retTiles xs) (Cover.strip (retTiles xs) xs) xs := by
  intro z hz hR
  have nh := (inRet e hz).mp hR
  have ha : z.key ∈ owners xs := owns hz
  obtain ⟨inH,kh,_⟩ := headSpec z.key ha
  rcases atMostTwo e le_rfl z.key ha z hz rfl with d|⟨ret,ten,side⟩
  · exact absurd d nh
  have hi := (returnInfo e le_rfl z.key ret).1
  have u := (Cover.Band.Trail.after _ e _ inH).1.2
  have w := (Cover.Band.Trail.after _ e _ hz).1.2
  rw [kh] at u
  have r := Cover.reach u w (by omega) ten
  have s9 : size (9 - (heads xs z.key).i) ≤ 512 := by
    have := size_mono (show 9 - (heads xs z.key).i ≤ 9 by omega)
    have s : size 9 = 512 := by norm_num [size]
    omega
  have n := headNotRet e z.key ha
  have g := Cover.enumerated e le_rfl
  rcases side with s0|sS
  · have big : ¬ z.x < 512 := by have := r.1 s0; omega
    unfold Cover.pick
    rw [if_neg big]
    obtain ⟨x0,rest,hs⟩ : ∃ x0 rest, xs = x0 :: rest :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_mem hz)
    have g' := g
    rw [hs, List.length_cons] at g'
    obtain ⟨i,_,rest',hr,q⟩ := Cover.routes_cons g'
    simp only [List.map_cons, List.cons.injEq] at q
    have nz := Cover.noZero (le_refl (0:ℤ)) hr
    have isx0 : heads xs z.key = x0 := by
      have m : heads xs z.key ∈ x0 :: rest := by rw [← hs]; exact inH
      rcases List.mem_cons.mp m with h|h
      · exact h
      · exfalso
        have := nz (Cover.forget (heads xs z.key)) (q.2 ▸ List.mem_map_of_mem h)
        exact this s0
    rw [Cover.stripHead _ hs (isx0 ▸ n), ← isx0, kh]
  · have small : z.x < 512 := by have := r.2 sS; omega
    unfold Cover.pick
    rw [if_pos small]
    obtain ⟨s1,s2,hs⟩ := List.append_of_mem inH
    have endR : Cover.R 11 (Cover.forget (heads xs z.key)).1 (Cover.forget (heads xs z.key)).2 =
        size 11 := by
      change Cover.R 11 (heads xs z.key).i (heads xs z.key).x = size 11
      rw [sS]
      exact Cover.rightEnd (by omega)
    have split : xs.map Cover.forget =
        s1.map Cover.forget ++ Cover.forget (heads xs z.key) :: s2.map Cover.forget := by
      conv_lhs => rw [hs]
      simp
    have last := Cover.endLast g (s1.map Cover.forget) (Cover.forget (heads xs z.key))
      (s2.map Cover.forget) split endR
    have s2e : s2 = [] := List.map_eq_nil_iff.mp last
    rw [s2e] at hs
    rw [Cover.stripLast _ hs n, kh]

end
#print axioms tilesNodup
#print axioms tileInj
#print axioms inRet
#print axioms headNotRet
#print axioms stripMem
#print axioms isHead
#print axioms stripNodup
#print axioms stripCard
#print axioms retCard
#print axioms retLevel
#print axioms followsRet
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
