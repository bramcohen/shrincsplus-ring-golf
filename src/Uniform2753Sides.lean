import Uniform2753SidesGeo
import Mathlib.Tactic.IntervalCases
import Uniform2753SidesG01
import Uniform2753SidesG02
import Uniform2753SidesG03
import Uniform2753SidesG04
import Uniform2753SidesG05
import Uniform2753SidesG06
import Uniform2753SidesG07
import Uniform2753SidesG08
import Uniform2753SidesG09
import Uniform2753SidesG10
import Uniform2753SidesG11
import Uniform2753SidesG12
import Uniform2753SidesG13
import Uniform2753SidesG14
import Uniform2753SidesG15
import Uniform2753SidesG16
import Uniform2753SidesG17
import Uniform2753SidesG18
import Uniform2753SidesG19
import Uniform2753SidesG20
import Uniform2753SidesG21
import Uniform2753SidesG22
import Uniform2753SidesG23
import Uniform2753SidesG24
import Uniform2753SidesG25
import Uniform2753SidesG26
import Uniform2753SidesG27
import Uniform2753SidesG28

/-! The `sides` premise of `SheetMass.jointResidual` for `g = 1 … 28`.

`cost g` is the price of the side pair built from the checked rows of `Uniform2753SidesGNN`.
`sides` supplies the premise with `cost := Sides.cost`, and `cost_eq` gives each value exactly
as a numerator over `2^(2K)`. The left side uses gap `g-1` and the right side gap `g`. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset
noncomputable section
namespace SheetMass
open Arrival
namespace Sides

/-- Checked left rows (gap `g-1`). -/
def left : ℕ → Trie
  | 1 => G01.left
  | 2 => G02.left
  | 3 => G03.left
  | 4 => G04.left
  | 5 => G05.left
  | 6 => G06.left
  | 7 => G07.left
  | 8 => G08.left
  | 9 => G09.left
  | 10 => G10.left
  | 11 => G11.left
  | 12 => G12.left
  | 13 => G13.left
  | 14 => G14.left
  | 15 => G15.left
  | 16 => G16.left
  | 17 => G17.left
  | 18 => G18.left
  | 19 => G19.left
  | 20 => G20.left
  | 21 => G21.left
  | 22 => G22.left
  | 23 => G23.left
  | 24 => G24.left
  | 25 => G25.left
  | 26 => G26.left
  | 27 => G27.left
  | 28 => G28.left
  | _ => .nil

/-- Checked right rows (gap `g`). -/
def right : ℕ → Trie
  | 1 => G01.right
  | 2 => G02.right
  | 3 => G03.right
  | 4 => G04.right
  | 5 => G05.right
  | 6 => G06.right
  | 7 => G07.right
  | 8 => G08.right
  | 9 => G09.right
  | 10 => G10.right
  | 11 => G11.right
  | 12 => G12.right
  | 13 => G13.right
  | 14 => G14.right
  | 15 => G15.right
  | 16 => G16.right
  | 17 => G17.right
  | 18 => G18.right
  | 19 => G19.right
  | 20 => G20.right
  | 21 => G21.right
  | 22 => G22.right
  | 23 => G23.right
  | 24 => G24.right
  | 25 => G25.right
  | 26 => G26.right
  | 27 => G27.right
  | 28 => G28.right
  | _ => .nil

def sideL (g : ℕ) : ℤ → ℤ → ℚ := (spec g (g-1)).A (left g)
def sideR (g : ℕ) : ℤ → ℤ → ℚ := (spec g g).A (right g)

def cost (g : ℕ) : ℚ := ∑ y ∈ possibleStarts g, productSide g (sideL g) (sideR g) y

theorem goodL (g : ℕ) (hg : g ∈ Icc 1 28) : (spec g (g-1)).Good (left g) := by
  simp only [mem_Icc] at hg
  obtain ⟨h1, h2⟩ := hg
  interval_cases g
  · exact G01.leftGood
  · exact G02.leftGood
  · exact G03.leftGood
  · exact G04.leftGood
  · exact G05.leftGood
  · exact G06.leftGood
  · exact G07.leftGood
  · exact G08.leftGood
  · exact G09.leftGood
  · exact G10.leftGood
  · exact G11.leftGood
  · exact G12.leftGood
  · exact G13.leftGood
  · exact G14.leftGood
  · exact G15.leftGood
  · exact G16.leftGood
  · exact G17.leftGood
  · exact G18.leftGood
  · exact G19.leftGood
  · exact G20.leftGood
  · exact G21.leftGood
  · exact G22.leftGood
  · exact G23.leftGood
  · exact G24.leftGood
  · exact G25.leftGood
  · exact G26.leftGood
  · exact G27.leftGood
  · exact G28.leftGood

theorem goodR (g : ℕ) (hg : g ∈ Icc 1 28) : (spec g g).Good (right g) := by
  simp only [mem_Icc] at hg
  obtain ⟨h1, h2⟩ := hg
  interval_cases g
  · exact G01.rightGood
  · exact G02.rightGood
  · exact G03.rightGood
  · exact G04.rightGood
  · exact G05.rightGood
  · exact G06.rightGood
  · exact G07.rightGood
  · exact G08.rightGood
  · exact G09.rightGood
  · exact G10.rightGood
  · exact G11.rightGood
  · exact G12.rightGood
  · exact G13.rightGood
  · exact G14.rightGood
  · exact G15.rightGood
  · exact G16.rightGood
  · exact G17.rightGood
  · exact G18.rightGood
  · exact G19.rightGood
  · exact G20.rightGood
  · exact G21.rightGood
  · exact G22.rightGood
  · exact G23.rightGood
  · exact G24.rightGood
  · exact G25.rightGood
  · exact G26.rightGood
  · exact G27.rightGood
  · exact G28.rightGood

/-- The side pair for `g ∈ [1,28]`. -/
def pair (g : ℕ) (hg : g ∈ Icc 1 28) : SidePair g :=
  pairOf g (by simp only [mem_Icc] at hg; omega) (left g) (right g) (goodL g hg) (goodR g hg)

theorem pair_price (g : ℕ) (hg : g ∈ Icc 1 28) : (pair g hg).price = cost g := rfl

/-- The `sides` premise of `jointResidual` with `cost := Sides.cost`. -/
theorem sides : ∀ g ∈ Icc 1 28, ∃ s : SidePair g, cost g = s.price :=
  fun g hg => ⟨pair g hg, rfl⟩

theorem foldSum (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun s y => s + f y) 0 = ∑ y ∈ range n, f y := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, sum_range_succ]; simp

theorem termEq (g : ℕ) (hg : 1 ≤ g) (hg2 : g ≤ 2048) (L R : Trie) (y : ℕ) (hy : y ≤ 2048 - g) :
    productSide g ((spec g (g-1)).A L) ((spec g g).A R) y =
      (((spec g (g-1)).val L y y * (spec g g).val R (2048-g-y) (2048-g-y) : ℕ) : ℚ) / 2^(2*K) := by
  unfold productSide
  have e1 : (spec g (g-1)).A L (y:ℤ) ((y:ℤ) + g - 1) = ((spec g (g-1)).val L y y : ℚ) / 2^K := by
    unfold Spec.A
    split_ifs with h
    · have : y = 0 := by omega
      subst this; simp [Spec.val]
    · have hm : min y (((y:ℤ) + g - 1 - ((spec g (g-1)).gap : ℕ)).toNat) = y := by
        rw [spec_gap]; omega
      simp only [Int.toNat_natCast, hm]
  have e2 : (spec g g).A R (2048 - (y:ℤ) - g) (2048 - (y:ℤ)) =
      ((spec g g).val R (2048-g-y) (2048-g-y) : ℚ) / 2^K := by
    unfold Spec.A
    split_ifs with h
    · have : 2048 - g - y = 0 := by omega
      rw [this]; simp [Spec.val]
    · have ht : (2048 - (y:ℤ) - g).toNat = 2048 - g - y := by omega
      have hm : min (2048 - g - y) ((2048 - (y:ℤ) - ((spec g g).gap : ℕ)).toNat) = 2048 - g - y := by
        rw [spec_gap]; omega
      rw [ht, hm]
  rw [e1, e2]; push_cast; ring

theorem costFormula (g : ℕ) (hg : 1 ≤ g) (hg2 : g ≤ 2048) (L R : Trie) :
    ∑ y ∈ possibleStarts g, productSide g ((spec g (g-1)).A L) ((spec g g).A R) y =
      (costNat g L R : ℚ) / 2^(2*K) := by
  have e : possibleStarts g = Ico ((0:ℕ):ℤ) ((2049 - g : ℕ):ℤ) := by
    ext y; simp only [possibleStarts, mem_Icc, mem_Ico]; omega
  rw [e, Spec.castIco, Nat.Ico_zero_eq_range, costNat, foldSum, Nat.cast_sum, sum_div]
  exact sum_congr rfl fun y hy => termEq g hg hg2 L R y (by simp only [mem_range] at hy; omega)

/-- Exact price numerators over `2^(2K)`. -/
def costNum : ℕ → ℕ
  | 1 => 21532921513247108671347678726417173683695556846838531886104439137202270130290786272
  | 2 => 359847257360089041423450430881069160013550022531684032169983229104157078278232799298
  | 3 => 2868612975978471931382439345130792784675966517096204067255897611292422617390443039988
  | 4 => 18171234131333290196881517367509408098651673025221231325583603466108293155286556099688
  | 5 => 62224695763256148449836786711260265836637072375633445541459341454142038625578137554763
  | 6 => 205035681065174975402361405495870134436421302998529909719375375331306057773767727794953
  | 7 => 627773491731497119171650878291457221823047189885791984701536508782437346326227136658023
  | 8 => 2170372677316839471044960550546039542665078825698857003427844527491893498897566171997489
  | 9 => 4358756284763297690829947786627430917029260223708338013153680938275347081551935345136272
  | 10 => 10627967289755239335103700885907825199562774439013546272431958859416779482642020753046233
  | 11 => 23698809779359508043333693404305104633015165569787064628730414273172372297649737432659888
  | 12 => 54721867498246866506478335057453935227448376705143282042905415034704973231049987628929560
  | 13 => 106980349186740625871541120991320927572145419981111336576463565510414341313586178674720564
  | 14 => 229401156702165602584123446182613085246091706233076677775919499773489083239011686658278913
  | 15 => 463724110850132068208204007944820788814166828445771220035412442948601756605490578188047094
  | 16 => 1144741245211149223599748317996726889611769809775074393643102144544946257324959776106052800
  | 17 => 1978086036050467534500079024504692097963202787252026086363402536732004615266899938953651916
  | 18 => 4618140455711638658848705838015930935470812104950472865444583087984427891652424652725081372
  | 19 => 10140809234010387895799422785010594924878021513789563789596395047279377839439656794949921359
  | 20 => 26774759687450515720646812051609532708061163210004998735445679902092002111229404309718992748
  | 21 => 67650001487432129400603190064755621878170372534203448181531294808755498728715574359834808879
  | 22 => 214180989952050467117340892600780927597864695481778467087954674890832175172717961758714412615
  | 23 => 649142055673713693424306944944552769514432127639778489263565630807324550979285345375432207806
  | 24 => 2285648720384423608116611483133981452960379453944026387229984302778635468380187002775082775814
  | 25 => 7129966931525071147467181299852265192864853556109845982214840251859478698892314306649409182945
  | 26 => 26063772456836907016322780619279834583606319856334754171575830776122995119576938516829987435614
  | 27 => 80334325296338005184960247274779075422989245824395393608323402924394749597294989982280395585331
  | 28 => 276794218923087394496313130999322713313899279772338049428078626673667110646655146299229269349649
  | _ => 0

theorem cost_eq : ∀ g ∈ Icc 1 28, cost g = (costNum g : ℚ) / 2^(2*K) := by
  intro g hg
  simp only [mem_Icc] at hg
  obtain ⟨h1, h2⟩ := hg
  rw [cost, sideL, sideR, costFormula g h1 (by omega)]
  interval_cases g
  · rw [show left 1 = G01.left from rfl, show right 1 = G01.right from rfl, G01.cost]; rfl
  · rw [show left 2 = G02.left from rfl, show right 2 = G02.right from rfl, G02.cost]; rfl
  · rw [show left 3 = G03.left from rfl, show right 3 = G03.right from rfl, G03.cost]; rfl
  · rw [show left 4 = G04.left from rfl, show right 4 = G04.right from rfl, G04.cost]; rfl
  · rw [show left 5 = G05.left from rfl, show right 5 = G05.right from rfl, G05.cost]; rfl
  · rw [show left 6 = G06.left from rfl, show right 6 = G06.right from rfl, G06.cost]; rfl
  · rw [show left 7 = G07.left from rfl, show right 7 = G07.right from rfl, G07.cost]; rfl
  · rw [show left 8 = G08.left from rfl, show right 8 = G08.right from rfl, G08.cost]; rfl
  · rw [show left 9 = G09.left from rfl, show right 9 = G09.right from rfl, G09.cost]; rfl
  · rw [show left 10 = G10.left from rfl, show right 10 = G10.right from rfl, G10.cost]; rfl
  · rw [show left 11 = G11.left from rfl, show right 11 = G11.right from rfl, G11.cost]; rfl
  · rw [show left 12 = G12.left from rfl, show right 12 = G12.right from rfl, G12.cost]; rfl
  · rw [show left 13 = G13.left from rfl, show right 13 = G13.right from rfl, G13.cost]; rfl
  · rw [show left 14 = G14.left from rfl, show right 14 = G14.right from rfl, G14.cost]; rfl
  · rw [show left 15 = G15.left from rfl, show right 15 = G15.right from rfl, G15.cost]; rfl
  · rw [show left 16 = G16.left from rfl, show right 16 = G16.right from rfl, G16.cost]; rfl
  · rw [show left 17 = G17.left from rfl, show right 17 = G17.right from rfl, G17.cost]; rfl
  · rw [show left 18 = G18.left from rfl, show right 18 = G18.right from rfl, G18.cost]; rfl
  · rw [show left 19 = G19.left from rfl, show right 19 = G19.right from rfl, G19.cost]; rfl
  · rw [show left 20 = G20.left from rfl, show right 20 = G20.right from rfl, G20.cost]; rfl
  · rw [show left 21 = G21.left from rfl, show right 21 = G21.right from rfl, G21.cost]; rfl
  · rw [show left 22 = G22.left from rfl, show right 22 = G22.right from rfl, G22.cost]; rfl
  · rw [show left 23 = G23.left from rfl, show right 23 = G23.right from rfl, G23.cost]; rfl
  · rw [show left 24 = G24.left from rfl, show right 24 = G24.right from rfl, G24.cost]; rfl
  · rw [show left 25 = G25.left from rfl, show right 25 = G25.right from rfl, G25.cost]; rfl
  · rw [show left 26 = G26.left from rfl, show right 26 = G26.right from rfl, G26.cost]; rfl
  · rw [show left 27 = G27.left from rfl, show right 27 = G27.right from rfl, G27.cost]; rfl
  · rw [show left 28 = G28.left from rfl, show right 28 = G28.right from rfl, G28.cost]; rfl

#print axioms sides
#print axioms cost_eq

end Sides
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
