import Uniform2754RimArithmeticEndCubicCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def cubic1755 : CheckedCubic :=
  ⟨[(false, true, true), (false, true, true), (false, true, true), (false, true, true)], ⟨463370625,9662055125080078125,1282573689169921875,56751048193359375⟩, by decide +kernel⟩

def cubic1759 : CheckedCubic :=
  ⟨[(false, true, true), (false, true, true), (false, true, true), (true, true, true)], ⟨383284290,4913574479054033364,600195185993770506,25020336478722783⟩, by decide +kernel⟩

def cubic1787 : CheckedCubic :=
  ⟨[(false, true, true), (false, true, true), (true, true, true), (false, true, true)], ⟨380429753,5809826312669286963,835703862475868199,40109784618200409⟩, by decide +kernel⟩

def cubic1791 : CheckedCubic :=
  ⟨[(false, true, true), (false, true, true), (true, true, true), (true, true, true)], ⟨307306724,2899118837479468320,400016172987718008,18651014081430666⟩, by decide +kernel⟩

def cubic2011 : CheckedCubic :=
  ⟨[(false, true, true), (true, true, true), (false, true, true), (false, true, true)], ⟨388627021,6556932118685451615,997859087066136765,50629081725715805⟩, by decide +kernel⟩

def cubic2015 : CheckedCubic :=
  ⟨[(false, true, true), (true, true, true), (false, true, true), (true, true, true)], ⟨310862150,3139917826570487772,457278000560035878,22700155404262149⟩, by decide +kernel⟩

def cubic2043 : CheckedCubic :=
  ⟨[(false, true, true), (true, true, true), (true, true, true), (false, true, true)], ⟨311418595,3803259363601562745,651721179086537841,37262924301919843⟩, by decide +kernel⟩

def cubic2047 : CheckedCubic :=
  ⟨[(false, true, true), (true, true, true), (true, true, true), (true, true, true)], ⟨239527512,1735715234611799232,302885076613909224,17883564316540812⟩, by decide +kernel⟩

def cubic3803 : CheckedCubic :=
  ⟨[(true, true, true), (false, true, true), (false, true, true), (false, true, true)], ⟨411993785,7642516731324868125,1140366609865546875,56751048193359375⟩, by decide +kernel⟩

def cubic3807 : CheckedCubic :=
  ⟨[(true, true, true), (false, true, true), (false, true, true), (true, true, true)], ⟨331907450,3678396294690018996,518637426973250802,25020336478722783⟩, by decide +kernel⟩

def cubic3835 : CheckedCubic :=
  ⟨[(true, true, true), (false, true, true), (true, true, true), (false, true, true)], ⟨329052913,4346082298363556835,722417145091926399,40109784618200409⟩, by decide +kernel⟩

def cubic3839 : CheckedCubic :=
  ⟨[(true, true, true), (false, true, true), (true, true, true), (true, true, true)], ⟨255929884,2004758478357530016,332104224383168952,18651014081430666⟩, by decide +kernel⟩

def cubic4059 : CheckedCubic :=
  ⟨[(true, true, true), (true, true, true), (false, true, true), (false, true, true)], ⟨337250181,4939304203078890399,865790042123758941,50629081725715805⟩, by decide +kernel⟩

def cubic4063 : CheckedCubic :=
  ⟨[(true, true, true), (true, true, true), (false, true, true), (true, true, true)], ⟨259485310,2180816191432092732,380478810144495750,22700155404262149⟩, by decide +kernel⟩

def cubic4091 : CheckedCubic :=
  ⟨[(true, true, true), (true, true, true), (true, true, true), (false, true, true)], ⟨260041755,2649547617599566857,543721395572259417,37262924301919843⟩, by decide +kernel⟩

def cubic4095 : CheckedCubic :=
  ⟨[(true, true, true), (true, true, true), (true, true, true), (true, true, true)], ⟨188150672,1064432113231067136,236833536101116656,17883564316540812⟩, by decide +kernel⟩

def cubicBank : ℕ → CheckedCubic
  | 1755 => cubic1755
  | 1759 => cubic1759
  | 1787 => cubic1787
  | 1791 => cubic1791
  | 2011 => cubic2011
  | 2015 => cubic2015
  | 2043 => cubic2043
  | 2047 => cubic2047
  | 3803 => cubic3803
  | 3807 => cubic3807
  | 3835 => cubic3835
  | 3839 => cubic3839
  | 4059 => cubic4059
  | 4063 => cubic4063
  | 4091 => cubic4091
  | 4095 => cubic4095
  | _ => cubic1755

def cubicK (p : Pattern) (f i : ℕ) : ℕ := useCubic cubicBank p f i

theorem cubicK_eq (p : Pattern) (f i : ℕ) :
    cubicK p f i = kernel p 0 f i := useCubic_eq cubicBank p f i

#print axioms cubicK_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
