import Alias29PinWideAdmit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {a : H → Path} {q z : ℕ} {b : Fin 11} {d : Fin 4}
theorem portionNN (a : H → Path) (w : Path) (i : Fin 11) (q z : ℕ) :
    0 ≤ portion a w i q z := nonnegAvg _
theorem laterZero {s : ℕ} (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (hb : 4*(b.val+1) ≤ s) (r : Ranks H) (fail : ¬test a w s q z r) :
    later b d w a r=0 := by
  have e (c : H → Column) (x : Column) : ¬beyond b d w a r c x :=
    fun h => fail (actual hs hq v hb h)
  simp [later,Masks.ind,e,avg]
theorem endPoint (hb : b.val ≤ 8) (r : Ranks H) : later b d w a r ≤ finalMean w a r := by
  apply avgMono
  intro c
  apply avgMono
  intro x
  have h : beyond b d w a r c x → finalEight w a r x c := by
    intro v
    exact ⟨fun i => v.2.2.2.1 _ (by omega) (by omega),v.2.2.2.2⟩
  simp only [Masks.ind]
  split_ifs <;> try norm_num
  all_goals tauto
theorem twelve (hq : Fintype.card H ≤ q) (v : Wave.valid q z) (hb : b.val ≤ 7) :
    avg (later b d w a) ≤ portion a w 8 q z * avg (finalMean w a) := by
  rw [←independent 8 _ (finalStable 8 (by decide))]
  apply avgMono
  intro r
  split
  · exact endPoint (by omega) r
  rename_i h
  exact (laterZero (s:=32) (by decide) hq v (by omega) r h).le
theorem sixteen (hq : Fintype.card H ≤ q) (v : Wave.valid q z) (hb : b.val ≤ 6) :
    avg (later b d w a) ≤ portion a w 7 q z * (portion a w 8 q z * avg (finalMean w a)) := by
  let F := fun r => if test a w 32 q z r then finalMean w a r else 0
  have ok (x : Row H 7) (r : Ranks H) : F (put 7 x r)=F r := by
    have h : deficit a w (put 7 x r) 32 = deficit a w r 32 := by
      funext k
      exact propext (not_congr (unchanged w a 7 x r (32+k.val) (by omega) (by omega)))
    unfold F
    apply if_congr _ (finalStable 7 (by decide) x r) rfl
    unfold test;rw [h]
  have k : avg F = portion a w 8 q z * avg (finalMean w a) :=
    independent 8 _ (finalStable 8 (by decide))
  rw [←k,←independent 7 F ok]
  apply avgMono
  intro r
  unfold F
  split
  · split
    · exact endPoint (by omega) r
    rename_i h
    exact (laterZero (s:=32) (by decide) hq v (by omega) r h).le
  rename_i h
  exact (laterZero (s:=28) (by decide) hq v (by omega) r h).le
#print axioms sixteen
#print axioms twelve
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
