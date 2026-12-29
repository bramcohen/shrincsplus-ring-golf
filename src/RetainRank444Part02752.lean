import RetainRankTable2752

namespace RetainPacked2752.Lookup.Degree4From4To4.Part0
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

private theorem r00400t0 : directMatrix 16 2 0 0 4 false true false 0 =
    0 := by decide +kernel
private theorem r00400t1 : directMatrix 16 2 0 0 4 false true false 1 =
    0 := by decide +kernel
private theorem r00400t2 : directMatrix 16 2 0 0 4 false true false 2 =
    0 := by decide +kernel
private theorem r00400t3 : directMatrix 16 2 0 0 4 false true false 3 =
    0 := by decide +kernel
private def r00400 : Line 0 0 4 false false :=
  line 0 0 4 false false
    0
    0
    0
    0
    r00400t0 r00400t1 r00400t2 r00400t3
private theorem r00401t0 : directMatrix 16 2 0 0 4 false true true 0 =
    0 := by decide +kernel
private theorem r00401t1 : directMatrix 16 2 0 0 4 false true true 1 =
    0 := by decide +kernel
private theorem r00401t2 : directMatrix 16 2 0 0 4 false true true 2 =
    0 := by decide +kernel
private theorem r00401t3 : directMatrix 16 2 0 0 4 false true true 3 =
    0 := by decide +kernel
private def r00401 : Line 0 0 4 false true :=
  line 0 0 4 false true
    0
    0
    0
    0
    r00401t0 r00401t1 r00401t2 r00401t3
private theorem r00410t0 : directMatrix 16 2 0 0 4 true true false 0 =
    0 := by decide +kernel
private theorem r00410t1 : directMatrix 16 2 0 0 4 true true false 1 =
    0 := by decide +kernel
private theorem r00410t2 : directMatrix 16 2 0 0 4 true true false 2 =
    0 := by decide +kernel
private theorem r00410t3 : directMatrix 16 2 0 0 4 true true false 3 =
    0 := by decide +kernel
private def r00410 : Line 0 0 4 true false :=
  line 0 0 4 true false
    0
    0
    0
    0
    r00410t0 r00410t1 r00410t2 r00410t3
private theorem r00411t0 : directMatrix 16 2 0 0 4 true true true 0 =
    0 := by decide +kernel
private theorem r00411t1 : directMatrix 16 2 0 0 4 true true true 1 =
    0 := by decide +kernel
private theorem r00411t2 : directMatrix 16 2 0 0 4 true true true 2 =
    0 := by decide +kernel
private theorem r00411t3 : directMatrix 16 2 0 0 4 true true true 3 =
    0 := by decide +kernel
private def r00411 : Line 0 0 4 true true :=
  line 0 0 4 true true
    0
    0
    0
    0
    r00411t0 r00411t1 r00411t2 r00411t3
private def r004 : ∀ i h, Line 0 0 4 i h
  | false, false => r00400
  | false, true => r00401
  | true, false => r00410
  | true, true => r00411

private theorem r01300t0 : directMatrix 16 2 0 1 3 false true false 0 =
    0 := by decide +kernel
private theorem r01300t1 : directMatrix 16 2 0 1 3 false true false 1 =
    0 := by decide +kernel
private theorem r01300t2 : directMatrix 16 2 0 1 3 false true false 2 =
    3525031941268994360338497294837924731954805835178618737727032322274603395755898704336719717085186486447096389434756522324543017630788053403176505892920030380107373183328740966400 := by decide +kernel
private theorem r01300t3 : directMatrix 16 2 0 1 3 false true false 3 =
    2398715434512136140750225056482361956136209703896704138052615881952187923845013172815037423104466206724093231530978537520233449946565830878982924268295371802826627758629584896000 := by decide +kernel
private def r01300 : Line 0 1 3 false false :=
  line 0 1 3 false false
    0
    0
    3525031941268994360338497294837924731954805835178618737727032322274603395755898704336719717085186486447096389434756522324543017630788053403176505892920030380107373183328740966400
    2398715434512136140750225056482361956136209703896704138052615881952187923845013172815037423104466206724093231530978537520233449946565830878982924268295371802826627758629584896000
    r01300t0 r01300t1 r01300t2 r01300t3
private theorem r01301t0 : directMatrix 16 2 0 1 3 false true true 0 =
    0 := by decide +kernel
private theorem r01301t1 : directMatrix 16 2 0 1 3 false true true 1 =
    0 := by decide +kernel
private theorem r01301t2 : directMatrix 16 2 0 1 3 false true true 2 =
    10971347440444951047457696031470238732617711957376093598830976114725449505093324386256947673014554130669344255690514067433373910905731026661664032412276386650262016730297448529920 := by decide +kernel
private theorem r01301t3 : directMatrix 16 2 0 1 3 false true true 3 =
    6104205910905004004247905252666363980997830427331486140157279638084103528524229818630595512030385045470274521137713102134808888841972370167951454681435620438021318494287560704000 := by decide +kernel
private def r01301 : Line 0 1 3 false true :=
  line 0 1 3 false true
    0
    0
    10971347440444951047457696031470238732617711957376093598830976114725449505093324386256947673014554130669344255690514067433373910905731026661664032412276386650262016730297448529920
    6104205910905004004247905252666363980997830427331486140157279638084103528524229818630595512030385045470274521137713102134808888841972370167951454681435620438021318494287560704000
    r01301t0 r01301t1 r01301t2 r01301t3
private theorem r01310t0 : directMatrix 16 2 0 1 3 true true false 0 =
    0 := by decide +kernel
private theorem r01310t1 : directMatrix 16 2 0 1 3 true true false 1 =
    0 := by decide +kernel
private theorem r01310t2 : directMatrix 16 2 0 1 3 true true false 2 =
    0 := by decide +kernel
private theorem r01310t3 : directMatrix 16 2 0 1 3 true true false 3 =
    0 := by decide +kernel
private def r01310 : Line 0 1 3 true false :=
  line 0 1 3 true false
    0
    0
    0
    0
    r01310t0 r01310t1 r01310t2 r01310t3
private theorem r01311t0 : directMatrix 16 2 0 1 3 true true true 0 =
    0 := by decide +kernel
private theorem r01311t1 : directMatrix 16 2 0 1 3 true true true 1 =
    0 := by decide +kernel
private theorem r01311t2 : directMatrix 16 2 0 1 3 true true true 2 =
    0 := by decide +kernel
private theorem r01311t3 : directMatrix 16 2 0 1 3 true true true 3 =
    0 := by decide +kernel
private def r01311 : Line 0 1 3 true true :=
  line 0 1 3 true true
    0
    0
    0
    0
    r01311t0 r01311t1 r01311t2 r01311t3
private def r013 : ∀ i h, Line 0 1 3 i h
  | false, false => r01300
  | false, true => r01301
  | true, false => r01310
  | true, true => r01311

def insert (b : Book) : Book :=
  let b := put b 0 0 4 r004
  let b := put b 0 1 3 r013
  b

end RetainPacked2752.Lookup.Degree4From4To4.Part0
