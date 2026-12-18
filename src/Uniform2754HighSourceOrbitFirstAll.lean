import Uniform2754HighSourceOrbitFirstWindow
import Uniform2754HighSourceOrbitFirstLoad29
import Uniform2754HighSourceOrbitFirstLoad30
import Uniform2754HighSourceOrbitFirstLoad41
import Uniform2754HighSourceOrbitFirstLoad52
import Uniform2754HighSourceOrbitFirstLoad63
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Contacts Cover Batch Contacts.Wave.Cyclic Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
noncomputable section
def firstU : ℕ → ℕ
  | 29 => firstU29
  | 30 => firstU30
  | 31 => firstU31
  | 32 => firstU32
  | 33 => firstU33
  | 34 => firstU34
  | 35 => firstU35
  | 36 => firstU36
  | 37 => firstU37
  | 38 => firstU38
  | 39 => firstU39
  | 40 => firstU40
  | 41 => firstU41
  | 42 => firstU42
  | 43 => firstU43
  | 44 => firstU44
  | 45 => firstU45
  | 46 => firstU46
  | 47 => firstU47
  | 48 => firstU48
  | 49 => firstU49
  | 50 => firstU50
  | 51 => firstU51
  | 52 => firstU52
  | 53 => firstU53
  | 54 => firstU54
  | 55 => firstU55
  | 56 => firstU56
  | 57 => firstU57
  | 58 => firstU58
  | 59 => firstU59
  | 60 => firstU60
  | 61 => firstU61
  | 62 => firstU62
  | 63 => firstU63
  | 64 => firstU64
  | 65 => firstU65
  | 66 => firstU66
  | 67 => firstU67
  | 68 => firstU68
  | 69 => firstU69
  | 70 => firstU70
  | 71 => firstU71
  | 72 => firstU72
  | 73 => firstU73
  | _ => 0
def firstD : ℕ → ℕ
  | 29 => firstD29
  | 30 => firstD30
  | 31 => firstD31
  | 32 => firstD32
  | 33 => firstD33
  | 34 => firstD34
  | 35 => firstD35
  | 36 => firstD36
  | 37 => firstD37
  | 38 => firstD38
  | 39 => firstD39
  | 40 => firstD40
  | 41 => firstD41
  | 42 => firstD42
  | 43 => firstD43
  | 44 => firstD44
  | 45 => firstD45
  | 46 => firstD46
  | 47 => firstD47
  | 48 => firstD48
  | 49 => firstD49
  | 50 => firstD50
  | 51 => firstD51
  | 52 => firstD52
  | 53 => firstD53
  | 54 => firstD54
  | 55 => firstD55
  | 56 => firstD56
  | 57 => firstD57
  | 58 => firstD58
  | 59 => firstD59
  | 60 => firstD60
  | 61 => firstD61
  | 62 => firstD62
  | 63 => firstD63
  | 64 => firstD64
  | 65 => firstD65
  | 66 => firstD66
  | 67 => firstD67
  | 68 => firstD68
  | 69 => firstD69
  | 70 => firstD70
  | 71 => firstD71
  | 72 => firstD72
  | 73 => firstD73
  | _ => 0
theorem allBooks (n : ℕ) (lo : 29 ≤ n) (hi : n ≤ 73) :
    Book n (cap n) (firstU n) (firstD n) := by
  interval_cases n
  · exact firstBook29
  · exact firstBook30
  · exact firstBook31
  · exact firstBook32
  · exact firstBook33
  · exact firstBook34
  · exact firstBook35
  · exact firstBook36
  · exact firstBook37
  · exact firstBook38
  · exact firstBook39
  · exact firstBook40
  · exact firstBook41
  · exact firstBook42
  · exact firstBook43
  · exact firstBook44
  · exact firstBook45
  · exact firstBook46
  · exact firstBook47
  · exact firstBook48
  · exact firstBook49
  · exact firstBook50
  · exact firstBook51
  · exact firstBook52
  · exact firstBook53
  · exact firstBook54
  · exact firstBook55
  · exact firstBook56
  · exact firstBook57
  · exact firstBook58
  · exact firstBook59
  · exact firstBook60
  · exact firstBook61
  · exact firstBook62
  · exact firstBook63
  · exact firstBook64
  · exact firstBook65
  · exact firstBook66
  · exact firstBook67
  · exact firstBook68
  · exact firstBook69
  · exact firstBook70
  · exact firstBook71
  · exact firstBook72
  · exact firstBook73

theorem allWindows {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
    (lo : 29 ≤ n) (hi : n ≤ 73) (l : 12 ≤ t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024) :
    (g*size h).toNat-Wave.residual n (firstU n) t h (g*size h).toNat ≤
      ∑ i,(allotment f p t h g i).card :=
  occupancyFirst (allBooks n lo hi) lo (by omega) l r hg time sites
#print axioms allWindows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
