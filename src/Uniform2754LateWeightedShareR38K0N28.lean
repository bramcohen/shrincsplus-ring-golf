import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR38K0N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,28,38⟩
def factors := Factors.ofNum 5537 10713 6256

private def p38 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d55075619e873f200d55075619e873f20000000000000000000d75075619e873f200d75075619e873f20000000000000000000d95075619e873f200d95075619e873f200d1a492ba06290ef00d15075619e873f200d3a492ba06290ef00d35075619e873f200d5a492ba06290ef00d55075619e873f200d7a492ba06290ef00d75075619e873f200d9a492ba06290ef00d95075619e873f200dba492ba06290ef00d9014856b0e6bd3⟩
private def g38 := p38.grid factors row 38 Table.last
private def v38 := p38.nextRatio factors row 38
private theorem ck38 : p38.check factors row 38 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h38 : Suffix factors row 38 g38 v38 :=
  Suffix.extend p38 (by decide) (Suffix.last factors row) ck38

private def p37 : Recipe := ⟨737,65538,0xd5be851109b82c7000000000000000000000000000000000000d72241109b618d9000000000000000000000000000000000000d74dfbe5e01e54700d903b3c3ea21bfe00d3f8e781cd571ff00d95aa383ed8f21600d551173420714d100d9cdfe9a0a1557c00d5bef580d04a47200db32a55638fa56a00d723c3df3a3593400db8d9279ec71e4600d75a2d7d89abb5400db9935ef77310bd00cf88fbce8cb26cc000000000000000000000000000000000000d92200faf1c298f000000000000000000000000000000000000d978db33a002d4f000000000000000000000000000000000000d9b0ff426c950b500d77287744662d9900d7481c6cd4151c700d7ee860adac359e00d7b60063ebfdf4600d94967762ecdeb800d9224a7fc7f579600d9b4ad1279677d300d97ad50b64a789f00db191ad63b7f8e200d9c0f17d0a47f6200db0cf456411fc9200d1ae9598d34f9ef⟩
private def g37 := p37.grid factors row 37 g38
private def v37 := p37.nextRatio factors row 37
private theorem ck37 : p37.check factors row 37 g38 v38 = true := by decide +kernel
private theorem h37 : Suffix factors row 37 g37 v37 :=
  Suffix.extend p37 (by decide) h38 ck37

private def p36 : Recipe := ⟨1025,65538,0xd98dd32c3d8ebfe00d94954f2f3bfea500d9aed991145e76a00d961847dca790bd00d9beb758f3fbfa200d96357d38cc864e00d9a958e2227abc300d938a4f7383f1db00d93910b25e1969800d7297cd45c65eec00d3101015a58eca600cd8fc0501d09cf4⟩
private def g36 := p36.grid factors row 36 g37
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 g37 v37 = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) h37 ck36

private def p35 : Recipe := ⟨453,69836,0xd7a8295dd96933400d7ad4d8fbce1c2000d7b0c57cc16089300d5df59d65b922ad00d702ba8cbe90ec700d70e132882d77c100cf2c2d69a531d0d00d1dfeca5588a7dc00d34e1615a9026e600dd60ecc7678a77300d933c51228acac400dd4129ddf1f30d500d91331dcd648abe00dd0d2d7aed539b000d7b335c1754de1200db8841eb82ef2a700d71574b7fa69d4500d997fad26d50a9300d386c3dcde6f4a700d1a73280557351e00c7f32c9defe718500d7a96c0707e7c0c00d7ae9038eb604f700d7b20825efdf16b00d5e133c18b9bbb700d703a7825695b4b00d70f001e1adc44636cf36ff24f2e1edc00d1e3caa86f5ec1100d3500517346c90200dd01802b552291500d9348f8fed84d7600dbd63f811e3044100d913ee7915b415000db8b8045e53f84700d7b4786aa3cc6e900db21ab42e21aade00d71661ad926e9ca00d92eb5f446b61b800d388b2de69d96c300d125d14d3aec9bc00c9020ac19cb338e⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨671,77738,0xd5754ec6d94171600d57a6c2a1b526a30000000000000000000d368a2f66a13c3200d386d6c172a1c3a0000000000000000000cb965a8bf1cca3b00cf18ae842a1ca2a00dba536103397ab200d76178dc1468a6700db562bfa6d4996600d7186e28c4b07fa00d9f718460bff25900d57e0c8cdab06b800d93cd48ebf4663f00d39b348a8eacead00d714e8b5dc5f37f00cfb0bf50995738300cd5917959efe09e00c505bc4e10162fe0000000000000000000d577bab18a71aa800d57cdb370c347e90000000000000000000d36b94015d9467200d389d8e969f51500000000000000000000cba78f071b2bc1d00cf1d1b842492c1400db3596481addfe700d7636f9996b936200d9f92eb6cfacbc600d71a11611fbfe0600d974ba42587eb6500d5807dcdd3c0ea000d7d80d9aa2de3af00d39e41d48b2363000d59ebfff73d42ca00cfb58a28144330200cd0195cbd38cbb700c5080abdc25392c⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨715,83264,0xd315af56ab695d1000000000000000000000000000000000000cfe8287771032f2000000000000000000000000000000000000c93dea0356ffc8c00d97c6dcd611dfa200d5370cde3a37f8400d91f6a6a6729e6800d3c8fd6036ea7b600d78354c0d1ab72b00d319424cd4a5eec00d5b69ac39bd661700d1077a94dff10b100d346593614ba43000cb7cffa77f8197800c972cc67b27b10700bfc361cd36f2504000000000000000000000000000000000000d3189a952c45d41000000000000000000000000000000000000cfee681c3049b1f000000000000000000000000000000000000c94b0e368efd98b00d918f3cbe71dd1b00d539da2c4244b9300d7aaa5fc6d5d50300d3cd557b56421e600d720a1207f5e52c00d31c3267c17041e00d548fd6da2b711100d10ab24904a6ee900d1ed6e9b0dbbfaa00cb848699171998e00c91928cc01cfbf400bfcc90646d8eb09⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨786,87558,0xd5aa5c978ea4b9c00d1d324f2c1393c900d53287d9da0897900d1433b87b78455000d381c728c9e057800cf6c22db1a910fa00d18d3479c0f23d900cd259526a51df5500cdee18dd481244b00c5f7addb3ebbf3500c5020fb4b5a707000bb2e7cfea53801c⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨671,91530,0xcb7bd09a5ec574f00cb88b3403707de000cb9129b558c8a5500c7a85740345366700c7fb5ea090f2cd600c91556d34a7557400bf258f41305956200c1a91889ae5449800c32281b3860761900d380e20fe34a24900cf2f0ec0eee292b00d3058ba2cb0375200cd8be19b9fc605200d130af50242376200cb96edb38f1d47400cf17adf6fa6a25f00c924596f9bb938400cb16a51a87c048f00c35237d0e2f858900c11487c5a336fdd00b78013052fa400000cb7f085b9fa737f00cb8beb0177e9a1000cb94617699aa68500c7adf3a15191b6200c9007d80d7188ea00c9182503d9147f136bf3f125b73f39d500c1b177b73655c9400c326b14a4a0821700d38b8becac6592100cf3116cfc2cb30d00d30e998e6462eb900cd8ea4a0732ced800d13d1e55f8c5d4d00cb9a2574cfff0a100cf26c600a0a680f00c92727a02a5860200cb306e61466121000c3566767a6f918600c12924c39bbfde800b78a4f62f312897⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨694,94900,0xc795136331c74e600c7a2c6480c519080000000000000000000c3c72013505f7fc00c5104403a136b740000000000000000000bbab323122ff00600bf042e39e9f819a00cfc1566287fa86600cb5c8f4288aef0f00cf261d6d7ade2c300c9b56e0f5e039e700cd48af79f76d6a100c7ac52bf9b54e2f00cb266c31d39b5ff00c52e2770e277cf900c741ab3088779c100bf8434ee9252b9300bd4535b1a4e2e3000b3bbfa5c889c0cb0000000000000000000c79c4633693979900c7aa0c24e0cb3c00000000000000000000c3d2c7d1d2cb1cd00c5165176c0b76f30000000000000000000bbdc5f8d1430fe300bf0eb4dc48c37ac00cfcef924e2288f300cb618eb489daa5a00cf312c44f87dc8000c9bc0dbf4526d5d00cd56e7b9b387a3700c7b3a596d73e16600cb365019591041f00c534596d664bbb400c75a3f86967afcb00bf8f8591ff1f1a900bd5bcf1be9b60a400b3d026737ba39c3⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨720,96715,0xc3b48d05792da52000000000000000000000000000000000000c10c5fd30cd2c08000000000000000000000000000000000000b94cdccb520a86b00cbe9c46f94e220300c778e7caec87b5e00cb3af5c30ac75dd00c5d0cc50ac4f88100c95aa9de359016800c3c05fe1be4fd1f00c735a662b41fe1600c1380baff1968de00c35d6941924f88700bb679ee24ad2c9300b96528460fa55d300af9c935212832e1000000000000000000000000000000000000c3c8e837ed83932000000000000000000000000000000000000c11d95ec5657a71000000000000000000000000000000000000b9914ef2e54534b00cfbaaf916aee33500c787488e8575a8d00cf1caecafeea1ba00c5e37d72255522000cd3956b1dd21f0900c3d4dfadea9cb0700cb17e2180f1720e00c149b70531a3faf00c73bd27748a2eb400bb8a2a7c6613cc700bd42d2daf37c53b00afedd7ca37089c8⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨1731,97562,0xcbd442c15c281b300c3a782be443888200cb2a7621af217cd00c303e6916df314100c944be0d660eea700bff32a89999b33400c71c1739ccf0d7000bd507b117a53db900c32ecc87056235400b74417ef2bdef7a00b9268be1d9d055200abc094d453649de⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨1022,121885,0xbdffa0bc5ea287200bf0ab8eb170de7900bf11e2fc4d74e2a00b9b5430babf005e00bb061ad273cbf8b00bb1ee0251d2e8fb36b11dfaa7c08d06e00b37433a139d2a0100b3fbd2803b667f400c95122504e0501100c382185716ed98700c757c9d467496a700c177605bcfe985000c526cdbbcef24ef00bf16c485f5c5aff00c192af499a47e5200bb2e981f003cfb900bd412c1e1a52b0c00b527695e96f444e00b3204bc4cb6a82900a908eb2f272c1b5⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨290,118547,0xb9f520eaecb3c7a00bb04a432ff62c070000000000000000000b5cbe1f3b888d2700b714782893d6d330000000000000000000ad70c443fd11ec900afb92f113f5c76500c531ffd2fa1fdb700bf5a53770f295e900c3409e254b339c400bd5a90c2a843d7100c11cb11dcd6ce0800bb0bb086e36c03100bd9ae784dde571500b7339670d903b7100b974b308991375600b14c2eb05e90af000af24d75647f42c500a51b7ce311ddcf4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨324,116542,0xb7038e3aff1d5a0000000000000000000000000000000000000b30a5aef4a8028e000000000000000000000000000000000000ab0e60d44525cf300c1226eb5c9b6dd800bb48e275e1d9d0d00bf361402df62d8e00b95030d8b28a65f00bd1a8dcf657ff7400b70b819a4dbb96600b9a51eae0b2add200b3377534c6b38d500b58f596fcfce5e700ad2970688a0a53b00ab345499a66f848009ff955fb5a61906⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨359,115532,0xbd205ecf9fa2a7e00b74541d9dde653300bb366172658002100b54f395a3c5ca9b00b91c92a081b416300b30b6e79f79392500b5a40c834100c1800af266e78d68ecda00b177814d356ebac00a78c1ca2eb8a3ce00a716a6d6033d860009b4f023f47cabc7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨320,116124,0xaddd93ec809660200adf081287c509bd00adfcef5e94b092a00a99b82cfed1ff0e00a9eec7a6545151900ab0f1cd8b1872ee369fb1c920ee5fd4d00a34611216a59a8600a3c0afa75eb16ca00b923d0d5e29607b00b345a023bf2659f00b7374843d78477b00b14b85b58d6664700b517b101ac6a8a700af02b3b1c134fc400b18ab524d9799fe00ab1e2a91754111b00ad35bcfd6a4924400a505dd7527b55d200a1c598fe7461f4f0097b7d02ed669a65⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨265,117012,0xa9dbcc676c0669900a9ee100eedc92a60000000000000000000a5aab1c4c18ae1400a7019db3ec3647700000000000000000009d37f1435b5b7f6009f85a65f122bd6200b522972385bb76a00af40bd55d9237fe00b33402f45ac83a200ad44c74427fb58100b114710cb456e6100a9fad2b1f87f8f200ad8e57a88f2010400a71f3bb8105ac1800a95eb38eae5c81a00a126bb7ff55216f009f08ec592e4b7f50093f1b4ba2f258c7⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨295,117173,0xa5ecade640c3055000000000000000000000000000000000000a1ea67be140b25700000000000000000000000000000000000099d6db9e147a03100b121c13d42acb7400ab3d9c8353e3c7b00af334870c74d1ed00a94253b6aa58d9f00ad157bb72cb8cf600a5fb6e48d19673900a99665e5b608da800a31fd6caec36bba00a5759dbb9577d63009d083e17e804610009b1d0e0536ba93d008fbf4ed50dc5daa⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨332,117258,0xad24941b76ce17c00a73e5b3267c647700ab35f8c171b3d2000a542c0051482e4600a917204fbe5ca4900a1f8e8a55d93dde00a592bc14a3d6c6f009f0e12c4cb0fa3300a15dfac2b0e266700975ccf149ff5509009701c3f9c4d5a02008b26311c7a9cc05⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨291,118326,0x9dbfd532038b902009dd1b3141a28a11009ddd6f12fc05feb009977ad52969fff00099c40ea02f9c9a20099ef93d4c1b1a7d368f86d55ebfe94ce009321368f2f2909a00938d307bdb2c44300a92877eacb1532f00a33ecd9089ad28900a7362acb59c1dae00a13e27eb034145700a510dc39db07314009de56dad1fa8a2700a177f852d03b0e9009b0598d1fba859f009d1ecc7f12587030093cf45925847e290091a1305be65df9d00878489b3a06c079⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨237,119360,0x99bc02fe40655a70099cd2f0a3fc2af500000000000000000009584401af53d5540095d551e3ab9b81a00000000000000000008d1aa65b9ce18c6008f5b57bb1f504b700a525d751cc1585d009f389e8792c613900a331393a7041729009d36174c2de67b100a10c245c34241c50099d92ea347a791e009d79acd79e1cf87009705c80c73a22220099443a5557b3f0e009105d83364125c8008de7c0763df82110083ba04383956288⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨268,119502,0x95ca266e3eccb1d00000000000000000000000000000000000091bddcade16ac8200000000000000000000000000000000000089ab29e1d055f0600a12339729d01e00009b33ed9bea0955c009f2ec3a53a3a1ab0099324369fb0b2b8009d0bd153944bd8d0095d7f78a255f47500997ffe606bf8978009305e89db5cf8a10095597d8ca95bb99008bd8aaf984cb0e4008b07131fd749ed5007f904fc6202120b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨304,119506,0x9d246b002bd10d900973336d857e4c62009b2ff4eda937873009531879a045a2c200990c734775522ca0091d4a0703af724000957bf1510e45a73008debd7a301e26df0091448b6dabdd56400873ce9b993bd00b0085de778c6679b03007b09fc24eedb1c4⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨261,120477,0x8d9fc18efa6ce68008db056c4c400ffe008dbb3ae6b473f650089581be3905344a00899da893ab265bc0089c54971f1cafff367f6628697f77e420083078fb6dd4fc35008369a9fec238c880099270b186151636009332ab70fced48f00972f31f567ed5fe00912c9b9e9927a5b009506061dce44485008dc2a66fef080cc0091630e71a4f24260089de6f03c493c16008d0bcf9f45c37120083a5b424dfc12df0081864be7bd762ca0077630e6a1ac6290⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨208,121386,0x899d471b6c81d2b0089ad37e01aa8f9400000000000000000008565928c7744b3d0085af8dfb890386c00000000000000000367d054dcd4278dab007f3dc76bd05ec29009523bddddfa8850008f2c62446ac3b8600932a0d7efb7e40f008d25163870799ac009101abac7eb3eca0089b85b2bed42682008d65a75431245c90085e10cc8e0c6c7800892fd07c7c5d72a007fde264d1a174c5007dcc26f116231730073969cc400bf9eb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨235,121395,0x85ac0e2c1a52cef000000000000000000000000000000000000819c84ce065fd46000000000000000000000000000000000000798d0b2284019f900912116a157f1de5008b282c3679d3781008f27f1ff073ef250089222035cf5c9bf008d01f7cbf41902f0085b8e614d8403d600896cf7e76f2f5240081e3d33619922f4008544fd25588f934007bb248290da4e7a0079f4ad3582692e8006f75341e009171e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨261,121285,0x8d22b4a2e8a1a500087284aa994c5097008b29d928ede49b9008522848e63d12730089037ff65488ff40081b7f5266b2db5800856acf11ed9d668007dc96cc0e2f234400813322a06efa22300772892f06bf9a760075cec1fddc9c50b0069fe6dae5699aeb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨200,122156,0x7d89514f7ab014e007d98e2cfe53656c007da31c6024f6310007943ebb19c27f000079849a77d1ed0170079a9756e84a640c366f5caf525916b570071f473d7d3cb1b60073560867ac36141008926268ff2a4f520083290e8bcf9a4e100872a42e966bbd5e00811f688409e4d8c0083fd3aab0717377007daa13b43b1c13c0081557c7f78bfcd80079c0d88575ea33d007d00b3b0fb3514600738e381ed4cf198007186570519ea9be00676276da011ecef⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨154,122935,0x798a12ba28d9a030079991b95935c3b900000000000000000007554920287cc7b8007599affd3102ff900000000000000000366d033331b996d16006f31c9826604f9f008523b3a030602f1007f24614570e4bef0083266a541a462ad007d19f1e98d9622d007ff791e1805a4450079a39c880fb90e4007d5a812f218a5450075c7eacf2cda99b007925c901b3bd18c006fc88a4e32ad5ba006dd55975c7ba70400639a9b3b0284525⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨186,122793,0x759b9dcf3516344000000000000000000000000000000000000718cc25a113ebb8000000000000000000000000000000000000698cf07b01f10e70081222bf69bd8ca4007b21eb90774699c007f25d830741f61c0079190fc8895914d007bfb813562cdf040075a7cc22edab11e00796489a4e0e30aa0071cfb52872e73a700753d4157d5cf8e8006ba5b034d4dfd2a006b00f67ed8a9f1c005f7d001df56fc42⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,122535,0x7d25325011a9278007723e81c5a1c182007b29845cbdcce9c00751b9ea0cd194f000790128d831b9f020071aadaf7bfdb129007565b43a4f193f3006dbc0ad7da94c4a00712f71f89d067b6006729659adf3c72f0065cfba5b8032d64005b09fdf98d718de⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,123071,0x6d7d0e415fe30de006d8b84304d4f0d9006d952aac40bc5f400693bc9feb5774a400697859e86eba87000699a9697206e382005dfc8b3407b445b0061d5d509f6508d8006340c3b5ba56d4b007924c06f10d33c400732272b7174e7a100772653aa7d75a51007116ae5f42a70110073f35429b3374ca006d9b8eb4720e33100714d3000ab1636d0069b01ac4602a499006bf4642af6e8d5700637736a452e5cd1005fab17430f7522600510ded136d01ce4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,123633,0x696ec045b810edd00697cdf425eeb34700000000000000000006534380984292220065759246ed2c966000000000000000000059857dcc605011b005dd5e38c8f2d7d3007517b1577618914006f149129daa3fa80073181ab079ca1df006d0892d8e9d4b11006fdb61faac6780e0069869bf5e55fe52006d434fd94bafc850065a0949a8ba89280069098b8d52e81b7005f7941f1436435e0055f27f60a5903fb0047740c1d2c54187⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,123599,0x656a539e5ef3f620000000000000000000000000000000000006146b6ff35d43ba000000000000000000000000000000000000557fec6634bfe0b00710a24b0e3b99a1006b0730f9fb4b42e006f0ad7e3a2426a40067f88e3a1fda66b006bc67423301628e0065756f6ce956893006936ed4547cfb750061852723ce0cbb50065016acc166e423005b1145ddbc57673004baaf72bf3dba8c00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,123807,0x6bfa0db630ba1520065f413569ad79f60069f994a160dffc10063dcd7207d88a420067a9cf373e29cb6006159cb7e55004cd00651913318b503fa005d42cd8be7c2676005f99ccc06b301860051be305ce13a3f00000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,125554,0x5d04cddffe8d9d3005d14cacecb1be5a005d1dd83d57c20ba00573152e8cef27cd00579f4ea61e62cdb0057d5743f52db81f004913aa3221a33ed004d5118bfa30bbbd004dcd79f2be2bb9a0067d6513d9e42e2c0061cdf0c281a1da20065cc3a4135a6c76005faca12a1e590cb00637251fa8291603005d24034a68a54cc005fba817395c547c0057f7a95664f6ce00059c0eee0cd25c84004f0b812170a93330000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,128251,0x57ab987ff002c360057c558bfecde201000000000000000000051b9bdebd6bdf7600534042bd64b2b070000000000000000000439f48ed3e0792700495b9a82d9442b300639c2c3857c9ced005d91120a8241c52006189c20aed0c4c4005b69ff2e6816b42005f329f7017a168d0057d662ba4a59f69005b6394c25d9de6400537d6c233e44fc1005581215196bc12b004b13d79a3b938800000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,130593,0x535d1f3f63c56a70000000000000000000000000000000000004d7df43b9bcf7520000000000000000000000000000000000003fac3a91968ea8a005f5771bcdeeff0a00594b852be255ccd005d41bee361808d1005724b8bc0ad171f0059e89624221c66d00536ef5614b6b262005714a3cbf51a13d004f12a3daa1b77e500513de46734d288900459f8d54c62f3440000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,132661,0x5b129fbaecbc9480055073ac89fcdc340057f965e2f7ef29a0051c7316dd272ab300557572958c25304004f11922cc144b56005194e1674fe4807004954ee7d9ce4b5e004bc7eca3cfd1028003bfff00bcfae78a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 11892055758146209196674745413378954439050369069769948821
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 14912514623023306805745395003113577255133764093104226751
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 18395714624129538605963632900606075479899743878927153483
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 22375975729613287021761713855000439917464473217650016850
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 26888384503787552684186906053587295451451980933896390390
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 31968887635835080234725551146918490444715124435509812025
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 37654399263777431128004019189095621500898706132338269030
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 43982921677228874524509978991565956896702151186519564719
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 50993679053036426594286574387690580289122855771018090130
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 58727263952293299795950749329797137538715988260822920014
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 67225796384607002444276090690352992889557455843532936747
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 76533095325264346766870902501104567798650038759313145696
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 86694862652560495072667961732160984129582259076885639159
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 97758879555666090819668674433836883101383071932163605208
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 109775215547720543000076078753860562531257815110957018370
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 122796450304179812122934669748165989182173610283956390717
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 136877908632715626516824475141791484889068869750423840598
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 152077908968135070679887736341683801298544075059335355167
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR38K0N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
