import Uniform2754ChainThreeAssign
import Uniform2754ChainThreeNamedSites

/-!
New module (no old counterpart). RC-reach, the geometric half of the RoleCert certificate. It
gives the named role sites of `docs/reduction/Uniform2754WorkerThreeFirstUse.md` §3 ("Named
roles"), in the coordinates of the note, for the actual named guides of `assign`
(far and middle are archived marker guides; near is the outward visit of `Pins.endpoint`).

**Coordinates.** Following §3, coordinates are relative to the target site at the cut `d+1`,
transported by doubling, modulo 2049, with all future turns reflected so that target bit `d` is
zero. That is `docAt t d y i := orient ((goal 0 t).dir d) ((goal 0 t).site (d+1)) y i`, and
`Geometry.orient` performs the reflection (`left = true` exactly when bit `d` is one).

**Results.**
* `markRole`: every seed of a journey that lands on the marker location
  `markLocation k u hd a v` has §3 site `ξ = 2^(a+1) − 1 − 1024 − v` at `d+1+a`, and after `n`
  further steps its site lies in `[ξ·2^n, (ξ+1)·2^n)` modulo 2049 (`reaches ξ n`). This is the
  note's "a marker with offset x fixes 2^(r+1)−1−1024−x by orientation".
* `outwardRole`: every seed of the outward visit after a marker at offset `size a` has
  `ξ = 2^(a+1)` at `d+2+a`, the note's near row ("the first free site at r = g+1").
* `farReach`, `middleReach`, `nearReach`: the same for the supports of `farGuide`,
  `middleGuide` and `(endpoint hj s k u).atCut ..`, at the role positions `rolePos` and lags of
  `NamedSites` (far: `ξ = 1026, 1028` at generation 0, 1; middle: `1027`; near: `2, 4`).
  Together with `NamedSites.missSound` these make every FirstUse test at a non-hit site an
  empty-subset test.

No hypotheses are introduced: every statement is unconditional on its inputs.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

namespace Project

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired
open Coins CarrierEvent CarrierEncode.OwnerCode

namespace NamedReach

variable {d a : ℕ}

/-! ### Arithmetic modulo 2049 -/

theorem sameIff {x y : ℤ} : Geometry.same x y ↔ x ≡ y [ZMOD 2049] := Iff.rfl

theorem siteAtVal (z : ℤ) : ((siteAt z).val : ℤ) ≡ z [ZMOD 2049] := by
  unfold siteAt
  simp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact Int.mod_modEq _ _

theorem stepVal (x : Site) (b : Bool) :
    ((_root_.Short2755.Primary.RootGame.Alias29.step x b).val : ℤ) ≡
      2 * (x.val : ℤ) + (b.toNat : ℤ) [ZMOD 2049] := by
  unfold _root_.Short2755.Primary.RootGame.Alias29.step
  simp only
  push_cast
  exact Int.mod_modEq _ _

theorem orientCongr (l : Bool) {s s' y y' : ℤ} (i : ℕ) (hs : s ≡ s' [ZMOD 2049])
    (hy : y ≡ y' [ZMOD 2049]) : Geometry.orient l s y i ≡ Geometry.orient l s' y' i [ZMOD 2049] := by
  cases l
  · simp only [Geometry.orient,Bool.false_eq_true,if_false]
    exact hy.sub (hs.mul_left _)
  · simp only [Geometry.orient,if_true]
    exact ((hs.mul_left _).sub hy).add_right _

/-- Two paths with the same turns differ by the doubled initial difference. -/
theorem pathDiff (P Q : Contacts.Path) (e : ∀ i, P.dir i = Q.dir i) (m : ℕ) :
    ((P.site m).val : ℤ) - (Q.site m).val ≡
      size m * (((P.site 0).val : ℤ) - (Q.site 0).val) [ZMOD 2049] := by
  induction m with
  | zero => simp [size]
  | succ m ih =>
    rw [P.follows,Q.follows,e m]
    have p := stepVal (P.site m) (Q.dir m)
    have q := stepVal (Q.site m) (Q.dir m)
    calc ((_root_.Short2755.Primary.RootGame.Alias29.step (P.site m) (Q.dir m)).val : ℤ) -
          (_root_.Short2755.Primary.RootGame.Alias29.step (Q.site m) (Q.dir m)).val
        ≡ (2 * ((P.site m).val : ℤ) + (Q.dir m).toNat) - (2 * (Q.site m).val + (Q.dir m).toNat)
          [ZMOD 2049] := p.sub q
      _ = 2 * (((P.site m).val : ℤ) - (Q.site m).val) := by ring
      _ ≡ 2 * (size m * (((P.site 0).val : ℤ) - (Q.site 0).val)) [ZMOD 2049] := ih.mul_left _
      _ = size (m+1) * (((P.site 0).val : ℤ) - (Q.site 0).val) := by rw [size_succ]; ring

/-- The §3 coordinate: relative to the target at `d+1`, reflected so that bit `d` is zero. -/
def docAt (t : Directions) (d : ℕ) (y : Site) (i : ℕ) : ℤ :=
  Geometry.orient ((goal 0 t).dir d) ((goal 0 t).site (d+1)).val y.val i

/-- Sibling frame and §3 frame at the same date are mirror images. -/
theorem flip (P : Contacts.Path) (d : ℕ) (y : ℤ) (i : ℕ) :
    Geometry.orient (!(P.dir d)) (Sibling P d).val y i + Geometry.orient (P.dir d) (P.site (d+1)).val y i ≡
      size (i+1) - 1 [ZMOD 2049] := by
  have sib := stepVal (P.site d) (!(P.dir d))
  have tgt : ((P.site (d+1)).val : ℤ) ≡ 2 * (P.site d).val + (P.dir d).toNat [ZMOD 2049] := by
    rw [P.follows]; exact stepVal _ _
  unfold Sibling
  have a := orientCongr (!(P.dir d)) i sib (Int.ModEq.refl y)
  have b := orientCongr (P.dir d) i tgt (Int.ModEq.refl y)
  refine (a.add b).trans (congrArg (· % (2049:ℤ)) ?_)
  rw [size_succ]
  cases P.dir d <;> simp only [Geometry.orient,Bool.not_false,Bool.not_true,if_true,
    Bool.false_eq_true,if_false,Bool.toNat_true,Bool.toNat_false] <;> push_cast <;> ring

/-- The target with root offset `root k u` and the normalized target share all turns. -/
theorem throughDiff (t : Directions) (c : Site) (m : ℕ) :
    ((Coins.through t c).site m).val - (((goal 0 t).site m).val : ℤ) ≡
      size m * c.val [ZMOD 2049] := by
  have h := pathDiff (Coins.through t c) (goal 0 t) (fun _ => rfl) m
  have z : (goal 0 t).site 0 = siteAt 0 := right t 0 (siteAt 0)
  have w : (Coins.through t c).site 0 = c := rfl
  rw [z,w] at h
  have v : ((siteAt 0).val : ℤ) = 0 := by decide
  rw [v,sub_zero] at h
  exact h

/-! ### Marker landings -/

/-- A marker landing at offset `v` of generation `a` in the frame at `d` sits at
`2^(a+1) − 1 − 1024 − v` in the §3 coordinates of the cut `d+1`. -/
theorem markSite (u : Fin 64) (hd : d < 44) (t : Directions) (v : ℤ) :
    docAt t d (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.normal (root k u) 0 (d+1+a) (markedSite (frameAt k u d t) a v)) a ≡
      size (a+1) - 1 - (1024 + v) [ZMOD 2049] := by
  set W := Coins.through t (root k u)
  set G := goal 0 t
  set f := frameAt k u d t
  set M := markedSite f a v
  set Y := Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.normal (root k u) 0 (d+1+a) M
  have fr : f = ⟨Sibling W d,!W.dir d⟩ := rfl
  have dirs : W.dir d = G.dir d := rfl
  -- the marked site in the sibling frame of the un-normalized target
  have hM : (M.val : ℤ) ≡
      (if f.reverse then size a * f.site.val + (size a - 1) - (1024+v)
        else size a * f.site.val + (1024+v)) [ZMOD 2049] := by
    have := siteAtVal (if f.reverse then size a * (f.site.val:ℤ) + (size a - 1) - (1024+v)
      else size a * f.site.val + (1024+v))
    simp only [M,markedSite]
    split_ifs at this ⊢ <;> exact this
  have hY : (Y.val : ℤ) ≡ M.val - size (d+1+a) * (root k u).val [ZMOD 2049] := by
    have := siteAtVal ((M.val:ℤ) - size (d+1+a-0) * (root k u).val)
    simpa [Y,Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.normal] using this
  -- siblings of the two targets differ by `2^(d+1) root`
  have sW := stepVal (W.site d) (!W.dir d)
  have sG := stepVal (G.site d) (!G.dir d)
  have td := throughDiff t (root k u) d
  have sib : ((Sibling W d).val : ℤ) - (Sibling G d).val ≡
      size (d+1) * (root k u).val [ZMOD 2049] := by
    unfold Sibling
    rw [dirs] at sW
    refine (sW.sub sG).trans ?_
    have : (2 * ((W.site d).val : ℤ) + (!G.dir d).toNat) - (2 * (G.site d).val + (!G.dir d).toNat)
        = 2 * (((W.site d).val : ℤ) - (G.site d).val) := by ring
    rw [this,size_succ,mul_assoc]
    exact td.mul_left _
  -- the sibling frame of the normalized target gives `1024+v`
  have frameG : Geometry.orient (!G.dir d) (Sibling G d).val Y.val a ≡ 1024 + v [ZMOD 2049] := by
    have e : size (d+1+a) = size a * size (d+1) := by rw [Nat.add_comm (d+1) a,size_add]
    have sib' : ((Sibling W d).val : ℤ) ≡ (Sibling G d).val + size (d+1) * (root k u).val
        [ZMOD 2049] := by
      have := sib.add_right ((Sibling G d).val : ℤ)
      simpa [sub_add_cancel,add_comm] using this
    rw [fr] at hM
    simp only at hM
    rw [dirs] at hM
    cases hb : G.dir d
    · simp only [hb,Bool.not_false,if_true] at hM ⊢
      unfold Geometry.orient
      simp only [if_true]
      calc size a * ((Sibling G d).val : ℤ) - Y.val + (size a - 1)
          ≡ size a * (Sibling G d).val - (M.val - size (d+1+a) * (root k u).val) + (size a - 1)
            [ZMOD 2049] := ((Int.ModEq.refl _).sub hY).add_right _
        _ ≡ size a * (Sibling G d).val -
              ((size a * ((Sibling G d).val + size (d+1) * (root k u).val) + (size a - 1)
                - (1024+v)) - size (d+1+a) * (root k u).val) + (size a - 1) [ZMOD 2049] :=
            ((Int.ModEq.refl _).sub ((hM.trans (((sib'.mul_left _).add_right _).sub_right _))
              |>.sub_right _)).add_right _
        _ = 1024 + v := by rw [e]; ring
    · simp only [hb,Bool.not_true,Bool.false_eq_true,if_false] at hM ⊢
      unfold Geometry.orient
      simp only [Bool.false_eq_true,if_false]
      calc (Y.val : ℤ) - size a * (Sibling G d).val
          ≡ (M.val - size (d+1+a) * (root k u).val) - size a * (Sibling G d).val [ZMOD 2049] :=
            hY.sub_right _
        _ ≡ (size a * ((Sibling G d).val + size (d+1) * (root k u).val) + (1024+v)
              - size (d+1+a) * (root k u).val) - size a * (Sibling G d).val [ZMOD 2049] :=
            ((hM.trans ((sib'.mul_left _).add_right _)).sub_right _).sub_right _
        _ = 1024 + v := by rw [e]; ring
  -- mirror into the §3 frame
  have fl := flip G d Y.val a
  have : docAt t d Y a = Geometry.orient (G.dir d) (G.site (d+1)).val Y.val a := rfl
  rw [this]
  have h2 := fl.sub_right (Geometry.orient (!G.dir d) (Sibling G d).val Y.val a)
  simp only [add_sub_cancel_left] at h2
  exact h2.trans ((Int.ModEq.refl _).sub frameG)

/-- Spread after the role site: `n` steps later the site lies in the doubled interval. -/
theorem spread (t : Directions) (x : Seed) (m n : ℕ) (ξ : ℤ) (h : docAt t d ((play x).site (d+1+m)) m ≡ ξ [ZMOD 2049]) :
    reaches ξ n (docAt t d ((play x).site (d+1+m+n)) (m+n)) := by
  have r := tapeReach (fun i => (play x).site i) (play x).dir
    (fun i => by rw [(play x).follows]; rfl) (d+1+m) n
  have o := orientReach ((goal 0 t).dir d) ((goal 0 t).site (d+1)).val m r
  exact Contacts.FrameOf.reachFrom h o

/-- Every seed of a journey landing on the marker of generation `a` and offset `v` has §3 site
`2^(a+1) − 1 − 1024 − v` at `d+1+a`, and descends from it afterwards. -/
theorem markRole (u : Fin 64) (hd : d < 44) {v : ℤ} {J : Journey (d+1+a)}
    (landing : J.atEnd = markLocation k u hd a v) {t : Directions} {x : Seed}
    (hx : x ∈ J.support t) (n : ℕ) :
    reaches (size (a+1) - 1 - (1024 + v)) n (docAt t d ((play x).site (d+1+a+n)) (a+n)) := by
  apply spread t x a n
  have l := J.land t x hx
  rw [landing] at l
  rw [l]
  exact markSite u hd t v

/-- The outward visit after a marker at offset `size a` has §3 site `2^(a+1)` at `d+2+a`. -/
theorem outwardRole (u : Fin 64) (hd : d < 44) (hi : d+1+a+1 ≤ 44) {J : Journey (d+1+a)}
    (landing : J.atEnd = markLocation k u hd a (size a)) {t : Directions} {x : Seed}
    (hx : x ∈ (J.visit (by omega) hi (outward k u hd a)).support t) (n : ℕ) :
    reaches (size (a+1)) n (docAt t d ((play x).site (d+1+(a+1)+n)) ((a+1)+n)) := by
  apply spread t x (a+1) n
  obtain ⟨h0,h1⟩ := memMeet.mp hx
  have l := J.land t x h0
  rw [landing] at l
  -- the outward step in the frame of `d`
  have st : (play x).site (d+1+(a+1)) =
      _root_.Short2755.Primary.RootGame.Alias29.step ((markLocation k u hd a (size a)).pos t)
        ((frameAt k u d t).turnBit false) := by
    rw [show d+1+(a+1) = d+1+a+1 by omega]; exact h1
  rw [st]
  set Y := (markLocation k u hd a (size a)).pos t
  have m := markSite (k:=k) (a:=a) u hd t (size a)
  change docAt t d Y a ≡ _ [ZMOD 2049] at m
  have bit : (frameAt k u d t).turnBit false = !(goal 0 t).dir d := by
    have e : (Coins.through t (root k u)).dir d = (goal 0 t).dir d := rfl
    simp only [FrameOf.turnBit,frameAt,e]
    cases (goal 0 t).dir d <;> rfl
  rw [bit]
  have os := orientStep ((goal 0 t).dir d) ((goal 0 t).site (d+1)).val Y.val
    (!(goal 0 t).dir d).toNat a
  have sv := stepVal Y (!(goal 0 t).dir d)
  have c1 : docAt t d (_root_.Short2755.Primary.RootGame.Alias29.step Y (!(goal 0 t).dir d)) (a+1)
      ≡ Geometry.orient ((goal 0 t).dir d) ((goal 0 t).site (d+1)).val
          (child Y.val (!(goal 0 t).dir d).toNat) (a+1) [ZMOD 2049] := by
    apply orientCongr _ _ (Int.ModEq.refl _)
    exact sv.trans (Int.mod_modEq _ _).symm
  refine c1.trans (os.trans ?_)
  have b1 : (if (goal 0 t).dir d then 1 - ((!(goal 0 t).dir d).toNat : ℤ)
      else ((!(goal 0 t).dir d).toNat : ℤ)) = 1 := by
    cases (goal 0 t).dir d <;> rfl
  rw [b1]
  unfold child
  refine (Int.mod_modEq _ _).trans ?_
  have := (m.mul_left 2).add_right (1:ℤ)
  refine this.trans ?_
  try simp only [size_succ]
  unfold Int.ModEq
  generalize size a = P
  omega

#print axioms markSite
#print axioms markRole
#print axioms outwardRole

/-! ### The named guides -/

/-- The far guide (generation `far s`, offset 0). -/
theorem farReach (hj : j.val ≤ 27) (u : Fin 64) {t : Directions} {x : Seed}
    (hx : x ∈ (farGuide j s hj k u).support t) (n : ℕ) :
    reaches (size (Ordinary2754.Triple.far s + 1) - 1 - 1024) n
      (docAt t j ((play x).site (j+1+Ordinary2754.Triple.far s+n))
        (Ordinary2754.Triple.far s + n)) := by
  have := markRole (k:=k) (d:=j.val) (a:=Ordinary2754.Triple.far s) u j.isLt
    (v:=0) (J:=rootHit (farTime hj s) k u (markLocation k u j.isLt (Ordinary2754.Triple.far s) 0))
    rfl hx n
  simpa using this

/-- The middle guide (generation 1, offset 1). -/
theorem middleReach (hj : j.val ≤ 27) (u : Fin 64) {t : Directions} {x : Seed}
    (hx : x ∈ (middleGuide j hj k u).support t) (n : ℕ) :
    reaches (size 2 - 1 - 1025) n (docAt t j ((play x).site (j+1+1+n)) (1 + n)) := by
  have := markRole (k:=k) (d:=j.val) (a:=1) u j.isLt (v:=1)
    (J:=rootHit (by omega : j.val+1+1 ≤ 44) k u (markLocation k u j.isLt 1 1)) rfl hx n
  simpa using this

/-- The near guide at the cut (generation `near s`, outward after offset `size (near s)`). -/
theorem nearReach (hj : j.val ≤ 27) (u : Fin 64) (lit : Bool) {t : Directions} {x : Seed}
    (hx : x ∈ ((endpoint hj s k u).atCut (nearTime hj s) (safeCut hj) lit).support t) (n : ℕ) :
    reaches (size (Ordinary2754.Triple.near s + 1)) n
      (docAt t j ((play x).site (j+1+(Ordinary2754.Triple.near s+1)+n))
        ((Ordinary2754.Triple.near s + 1) + n)) := by
  have sub : x ∈ (endpoint hj s k u).support t := by
    unfold Journey.atCut at hx
    split at hx
    · exact (memMeet.mp hx).1
    · exact hx
  exact outwardRole (k:=k) (d:=j.val) (a:=Ordinary2754.Triple.near s) u j.isLt (nearTime hj s)
    rfl sub n

#print axioms farReach
#print axioms middleReach
#print axioms nearReach

/-! ### The role positions of `NamedSites` -/

theorem farZero : Geometry.same (size (0+1) - 1 - 1024) (NamedSites.rolePos 0) := by
  unfold Geometry.same size; simp only [NamedSites.rolePos]; decide
theorem farOne : Geometry.same (size (1+1) - 1 - 1024) (NamedSites.rolePos 1) := by
  unfold Geometry.same size; simp only [NamedSites.rolePos]; decide
theorem middleSite : Geometry.same (size 2 - 1 - 1025) (NamedSites.rolePos 2) := by
  unfold Geometry.same size; simp only [NamedSites.rolePos]; decide
theorem nearZero : Geometry.same (size (0+1)) (NamedSites.rolePos 3) := by
  unfold Geometry.same size; simp only [NamedSites.rolePos]; decide
theorem nearOne : Geometry.same (size (1+1)) (NamedSites.rolePos 4) := by
  unfold Geometry.same size; simp only [NamedSites.rolePos]; decide

#print axioms farZero
#print axioms nearOne

#print axioms sameIff
#print axioms siteAtVal
#print axioms stepVal
#print axioms orientCongr
#print axioms pathDiff
#print axioms flip
#print axioms throughDiff
#print axioms spread
#print axioms farOne
#print axioms middleSite
#print axioms nearZero

end NamedReach
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
