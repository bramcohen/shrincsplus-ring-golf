import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR33K0N26

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,26,33⟩
def factors := Factors.ofNum 5492 10585 6209

private def p33 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d54c704043c3a43000000000000000000000000000000000000d74c704043c3a43000000000000000000000000000000000000d94c704043c3a4300d19f8c5054b48d300d14c704043c3a4300d39f8c5054b48d300d34c704043c3a4300d59f8c5054b48d300d54c704043c3a4300d79f8c5054b48d300d74c704043c3a4300d99f8c5054b48d300d94c704043c3a4300db9f8c5054b48d300d9014856b0e6bd3⟩
private def g33 := p33.grid factors row 33 Table.last
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) (Suffix.last factors row) ck33

private def p32 : Recipe := ⟨742,65538,0xd76d096c9103ad800d7436abd381a49300d7e73117d63a44300d7afbb8e340ed5000d94483378765fc100d91e2019ef0955500d9ae28577abcbcb00d97559caeb4fb3b00db14d34e5e67d7500d9ba3408a58263a00db084b30c6344d600d1855a0ae864889⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨487,65538,0xd959fc551bfa5de00d95c8452a6128dc00d95e2de786bb6da00d91a80d487a74b100d927b3a75605ec600d92f38dc75847f500d1d98b66fb2b28300d572988eae72e7b00d5fb7baae8fe19500dd635dda7066d4d00d946642eb3163b300dd8013c572ff00300d95e2e773a96b6000dd8ceaee32349d400d95f4fd9aaba9a300dd77a0fe2c7eaea00d933fe8760c4d5b00dd12a7a0a2f3fe900d727a12bdf4969800d58a558fb35c15c00cbd7e193f63972300d95b44883f2a47000d95dcc85c94276c00d95f761aa9eb56c00d91bbf558900ed800d928f228575f8ed00d930775d76de21c00d1e8a2ba1b936c900d5765e63768cf8e00d5ff417fb1182a800dbfb1bf58644bfa00d94775d4b0c1ac400dd1274b6b09201200d95f61875aa54a600dd1c25b87475b9d00d960980ccdea83200dd0db7fda3f50fb00d9353d08621e78100db8a6af77c4890800d7298416435672000d50bd05c3da6c5f00cbe5c9a233a6579⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨354,69882,0xd7a550a1c9c8fae00d7a9cc58cab6e220000000000000000000d5eb8905ebea08200d7057e7955f08820000000000000000000cf586ec3f05ead300d1bdb32c657da7800dd5c60e02b95bce00d92feeb4026f22900dd3cf17e51fc62500d90fb18b7525c4e00dd097c75c819be400d7acdfb40f0faa400db828e4bdefd4d000d70fb71eb0bb5d700d98d8588a76efbf00d34f00e98b49ca800d13974b715ebb7e00c7be6933875d7b00000000000000000000d7a8bd73a98a96d00d7ad3cf622528cd0000000000000000000d5f03998646cd4300d707e3870060c330000000000000000000cf63494970c42d200d1c449ed34d131400dbf650d1d28a78e00d93219f6dd4090200dbca8bea3fdf68400d911ba04bc2098d00db8166a94bd936c00d7b052e7417cca000db19fe1a46a085c00d712244662869c000d922ff26ec18aed00d352a752a1cc9a700cfbf74286b9406c00c7b263a0a4116e3⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨356,78037,0xd56a90d35cc0efa000000000000000000000000000000000000d361e7f9f772f7f000000000000000000000000000000000000cd13cfa66a95fd700db9e677320b048100d75b7dae880036900db4ed81a7cc5efc00d711db8effa728c00d9e6b463e43fe0700d56ec66b769919000d92b219112903b500d379b32e65e173200d5e93851c68c17a00cf346b97e29e61700cd44d11fc20142100c384f49cbb08bdb000000000000000000000000000000000000d56f096592f91d8000000000000000000000000000000000000d3669d62575c9b3000000000000000000000000000000000000cd1a1f2fb59bfac00db2d06661673d6500d75f6a50c6cf67f00d9e8b3aa0f1747000d7150ebe6b5d8c600d964931de2ceb1300d57346a6d80054100d7b914b0ff8cbef00d37e904b341df7000d56b0816031964400cf38be21e3c09e200cbd9f0c50000ab700c380a55a9dc59dc⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨607,84259,0xd908b0f1ff3bb8b00d52b2d18141cf9400d78bf2b4b450eae00d3af9812d03b4f600d704b9d271c8a2b00d1ff04c56ee387e00d51ac9d22b0e3ea00cfb6b5d0ca9ccba00d178ca853e56d8a00c9a6e8f70c8108600c7a33912f29be2600bf01e27a4f03f64⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨665,89422,0xcf1729e6d5cc69700cf20348473d00da00cf2624b0d6a7ad200cb46b865b20a27200cb84c1b3ff86c1400cba81aa78fc308f32c1be009ab572c9d00c55a97b6dc2141400c5dd81e69ee038800d7070c715d59e1500d1a22d48202ef5700d56e48f208cae2800d11852259ecc8cf00d3b763a8dd56a8c00cf2a305feda75d200d1a1a94171b31c200cbbe88cb6cb397800cdb7206e0c7948100c716d06e54ddae500c3abf26d0b974cb00bb287aae54e44d000cf194627e6997c600cf2250c5849d20800cf2840f1e774c0100cb4a913fa6af02100cb889a8df42b9c200cbabf3818467e3f32c1e575b90cfb96400c560ecde630068800c5e3d70e25bf5ff00d70b8f396994d6400d1a4ac98fe924b600d576fdd42bdbd6f00d11a1206d13845600d3c475b028f873300cf2c4ca0fe7470100d1b345227bca5d200cbc261a5615872700cdd8f473a6d097f00c719fb02184d42000c3c2cb519579ccd00bb305c6e466c344⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨716,93433,0xcb31e11dfad8f0400cb3bc8c2c18a7630000000000000000000c765123025f186f00c7a8a5b40f17e7f0000000000000000000bf3e3cf6cd25f5000c19e6522674ea0100d3423b75b67ddc800cdf726eb7d2a30c00d1acdb5cac195d500cd4173758d1f5e100cfe955244fc12fe00cb42af0aa10eef600cdc1a7b2113399a00c7d5cd61fa352fb00c9fde1a9bb62fda00c339b830759c46300bfe3aec4fcaf1da00b74cd00dfe03a890000000000000000000cb36c29b57570ed00cb40b6be69678e40000000000000000000c76d4236be4ab6800c7b124af646283c0000000000000000000bf61cbc71393a8c00c1adf98cad82cfb00d348c75617ae86300cdfd9d01872b7e400d1b890a5d54d9f500cd45d2adf7362a300cff95b13e592a5f00cb47a58942ec4a700cdd4ed8fb08424d00c7de7e7796dda5700cb0f0a76fc9ed8d00c3421b32ab972ec00bffe6cd5dce63b300b75aadc3aeb49a1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨758,95630,0xc74f7feea09e191000000000000000000000000000000000000c3a6c70f17604ce000000000000000000000000000000000000bbebb6a462c062600cf6ab2258e74b3f00cb186ef251cdc3900cdd8213ae701d6500c95e6bcd296d10700cd07ce52c7daa4000c75840e2edca1ae00c9dfb452bbeeafa00c3e9758eeee8af400c713e4bef2a203200bf19efe045625de00bd042e87840ef7b00b32af1d8c610e69000000000000000000000000000000000000c7580dc14eb5439000000000000000000000000000000000000c3b54f0bf693108000000000000000000000000000000000000bd1261a94fa23e700cf72ad3a123aaef00cb1e46232c54e6200cde5cbaa56b3e7900c96633013e13bff00cd10bac0af297a700c760e75b9b71d2500c9f414c314c650700c3f8a0dd3e29e9c00c723f6b1cf4210c00bf28a26e78cf5e400bd130298dbea8aa00b3401355f72e470⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨982,96785,0xcf5f6ac37ccd05200c73aea41e54926500cdc3b109e2395d500c58538258fa51ea00cbf0408aeab470600c3784571d22de1900c9b60e0910bcad500bff9ba809cd7ac700c5d2aee3750b60800b9b00938c10b83900bba1841b3ec29d300adf371bf6eb9cab⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1478,97852,0xbf5c819e5ff252500bf69d232480840c00bf7290da5082efb00bb6e694ccad086100bbb5ecab0045a4800bbdeabf4dd0b78900b3256fa4c52bea500b5723692c36638400b5f7f3f6f3720c400c7b0af6fdef0a0500c34b56fc40441c800c712531e20e89c900c191c495f2526fa00c526932010455b800bf788608cdb72f800c1f3c410f8ce88400bbf88747349d2d800bde0ff9e9c87b3200b724e6c43cdd8a600b504b652989ca0a00ab4488c34b9c41600bf5c819e5ff252500bf69d232480840c00bf7290da5082efb00bb6e694ccad086100bbb5ecab0045a4800bbdeabf4dd0b78900b3256fa4c52bea500b5723692c36638400b5f7f3f6f3720c400c7b0af6fdef0a0500c34b56fc40441c800c712531e20e89c900c191c495f2526fa00c526932010455b800bf788608cdb72f800c1f3c410f8ce88400bbf88747349d2d800bde0ff9e9c87b3200b724e6c43cdd8a600b504b652989ca0a00ab4488c34b9c416⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨619,98720,0xbb647432c8720f300bb7197aef65d1770000000000000000000b78732ed9784b6c00b7d44769e04eaf00000000000000000000af7afd531084b3c00b1bcb84d10ae62000c3b92b58023259100bf508abcdd4847100c3158aad281dc1800bd952abb972576a00c129189ab84c09f00bb7ac449ba2d69700bf00f1e0eeef7c700b903e7f0aeb91c000bb1497958cd229d00b34cb3b4279c52f00b1108f808003c4d00a761c96a7a25dc30000000000000000000bb647432c8720f300bb7197aef65d1770000000000000000000b78732ed9784b6c00b7d44769e04eaf00000000000000000000af7afd531084b3c00b1bcb84d10ae62000c3b92b58023259100bf508abcdd4847100c3158aad281dc1800bd952abb972576a00c129189ab84c09f00bb7ac449ba2d69700bf00f1e0eeef7c700b903e7f0aeb91c000bb1497958cd229d00b34cb3b4279c52f00b1108f808003c4d00a761c96a7a25dc3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨662,98743,0xb77952ebdd3bb6c000000000000000000000000000000000000b3ca29daac0aa62000000000000000000000000000000000000ad1a0a70891f94f00bfbe9d2f0d227cc00bb54a8927820f4000bf196cd9ccc51be00b99b6db47a7fa6c00bd2f4fef3ada59500b78428b5b6948be00bb0aa3fad6cfa4900b50ab3c8aa0f80000b729f86c55b513700af2edd08a1c2c4900ad211b66a8de45000a342323987b4126000000000000000000000000000000000000b77952ebdd3bb6c000000000000000000000000000000000000b3ca29daac0aa62000000000000000000000000000000000000ad1a0a70891f94f00bfbe9d2f0d227cc00bb54a8927820f4000bf196cd9ccc51be00b99b6db47a7fa6c00bd2f4fef3ada59500b78428b5b6948be00bb0aa3fad6cfa4900b50ab3c8aa0f80000b729f86c55b513700af2edd08a1c2c4900ad211b66a8de45000a342323987b4126⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨780,98573,0xbbc69b4075490e300b75b02affa5e6d100bb1ed74d838091200b5a38cbf1aa69af00b934ca69909a51800b389c8af9b3f11b00b70ba4fad001c5500afff4d7a362def000b31a1fe9cf64f1f00a9a0fa9dca556ef00a902a986a97496f009dd366708cf5573⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨399,123529,0xb181d9a8708ae6600b192a5190e909f700b19dacd8d77acf200ad35d8b1e79747000ad76d6900aaec7100ad9bde97bb8256832a3308c86b221a0000a5cac0da04883d500a73be992daa05e100bd1207823fbc71e00b7309640856dfed00bb131d3f0ea225c00b523106fde0c15c00b7ce0054f2c328100b1a530a5ff66a0700b5312abf07e72f400adb35e47a2febe800afc190cf54d157e00a770df7c07c9c8600a53429512aa7575009b20a2c3421347c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨287,120414,0xad6c18cfdfb684100ad7b6d39e9761ca0000000000000000000a9368cd2fa4298900a97abeb5ddce3ff00000000000000000009fa8393ed6800a400a30f305defb2ec200b7ddc714934067000b30a0b8e5fb805900b5ebc775d50f0df00b104eda1c7334c000b3a9beefffa24c900ad8626e85a27d9600b127a4c28944d7100a9a8669cfeeeec800abf248e8df9bd1d00a39c1092c8123a200a156e12ee2b34e0009742a5f31e89f09⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,118655,0xa96b0acc54e9dfc000000000000000000000000000000000000a55c8d5de2be0050000000000000000000000000000000000009d3bcd65fa3b23b00b3b6e23765c78ee00ade89972c2710e200b1cb26e70bcd14000abe82d78a60e1a100af96ce33e3b97c800a976de3d04b91a600ad2394d104f830d00a59d4fb316a368c00a90461edaa94c04009f6c359b4d60b81009d6aec426f4f03800931dc0cf25f5418⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨356,117744,0xafa3c23c7833e7200a9d1559780683c200adba6b1bbd0ad0700a7d4910879e334e00ab8a8a6a259ac1f00a569229900ab7fe00a918f452361c6c700a1795dd0a04289500a3dea30b034aa750099cf54a6a11f8e5009942ad31c8fe526008d6694d8758de1c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨311,118279,0xa1373fb43a5739400a144072a8d30d2300a14c6bc4de73caf009d003f76407a525009d359c1fdfbfdc9009d5403c89f476773291ee42c0bcf2d6000957affd940e7c24009705369e08ce80300ab994638e04a4b400a5c1022fd05dc4f00a9abe54e3d1947600a3bf233a8f924ff00a77698ef7374a3d00a152239904141e200a3ff66d648b62f3009d674f03c22f1a3009f7dcbf8af2aada0097311a4a4c738f80093fa1d947d357e70089dbd3a8af37748⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨251,119004,0x9d2ddf72bea6ed9009d39f20fca0927400000000000000000009902dcfa468b42b00993b00ce7866f9600000000000000000008f604e36d8d71570091c1b0c41e6b60500a789ee94fbfd6dd00a1abdbc4aeb3c2a00a59a02eafee07a7009fa8b8ef24210e100a3679b0607411e7009d426276dc0a28b009ff78fa57d40c31009960954c340f2b4009ba8a41948dfe580093557b0025f2a10009125e73ba1f1c2800870d31da7124fdb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨278,118980,0x993175e92b935de00000000000000000000000000000000000095245ae49e184f40000000000000000000000000000000000008d08a7b4355778c00a37d202ec50c514009d9b858ce0d973000a18d94f08ad212e009b9a3b4a3a20822009f5fb05c64d735500993b032a01bfc57009bf633c6d4f9e2f009559d472a5f1d830097bdc78521aa350008f2f3e6d27b726d008d3ab5a5a77e5900081e2eaf3f32355e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨305,118898,0x9f76ae6f1214c46009992072eeb5ab5f009d871ae28b94f3e0097911519550a64e009b59c32c4c402f7009532dfdadd32ecf0097e7e782635cb6500913e4c75dbae58300939c068abe38d1f0089876e96c4c92d600891c23530240126007d37408659e7e61⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨240,119806,0x910b25c262feece00911601aed26c67300911d23750a68eb4008bb503f3d02b436008d078462a193564008d2129b25fcda2d3281b3ea6dba339f0008544e4085a63ff20085be0fb11a999d5009b72e758ea53ef3009589d615c4741b000997ef43bffaf8b000938376aab546f3700974b7138d3e6553009121ff5851120030093bfbef4ef62a6e008d316fcedaf381f008f4c4d3541a0f420087041bfd9e649860083cc3709e2a61a00079ace91198589ac⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨188,120639,0x8d053ffcbae6d96008d0f92014bea8b7000000000000000000087be5d2ae0053f100890eb9788cf39f000000000000000000327f3cb4d276b403b0081869ecbf202cc9009767e5ec074296d00917ad5c440d4d51009571aaf3a6d3855008f7342bb67dd0460093405893f956914008d16c88ceeac7da008fbbf1231858b3200892e8af59adbf14008b74977150d368a0083264a1d30057980081101ca8104790f0075ea8bd0ab17a37⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨221,120578,0x890a7f000802aa100000000000000000000000000000000000083fcd4fea9c1bf40000000000000000000000000000000000007bdf25f060e17a900935e266a4ad0e2c008d6f008d58f4d3e0091689ca8921308a008b6957c2bb4785c008f3b5b303bf4c32008912b635a88bf38008bbe23129b9463100852be7314e3dfd400878a9ea6ee6f3de007f09be4b6082e4e007d24f36eddc83da0071bcb596885b792⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,120395,0x8f59eb902b840e2008968e5dfda786b1008d64cb55c396d1f008763f2f0b2af556008b382eeb1debb1300850dfed9e9c8a280087b52891fdccd7e0081177a591458da2008370fb88f21a94e00796340c6adb28110079021e5d67972e7006d2578daae46572⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,120953,0x7fd633653e7b91d007fe87e818c16dba007ff4b3c75210d9c007b83037749b4ded007bcf3fa0e035ed1007bfa5884b32a5c700712308fe438cf9b00751570f7d25f04900757bfda43275b6a008b51a906d1d3aae00855f06ea7de415b008958fdfa98544b7008355cc53b905dc200872821f243bc8da007ffcc96e953cd2c00838d647bb574d00007d0ab7139e67d3d007f2694d4c1fd1ea0075bd08475fc0a210071bdcb566bb06ab006309b0b49558387⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,121498,0x7bbb9c6ed8bd636007bcd35b4aab1de50000000000000000000777184fad4b586d0077c2fbdcf1c117900000000000000000006bb8747d06e356b007114a4a123c13e600873bf0bcbe245af0081475e26bdd15750085419798591c0e8007f3de1ed0d3375400831445e17ab4be4007bd95a27546b247007f7a4e7321bed240077f89ebc1b546bc007b343019d455a030071be1125d14e1ac0067d8c413e6169b500594ed82a01ac66d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121436,0x77ae837dbf7768e00000000000000000000000000000000000073825a49e90a4e700000000000000000000000000000000000067b1b41987770f50083269bf29ee5638007d31530ce149d4900812c55f7d1b03ca007b2935098d7d2a3007f031b2ca8cfd280077bc289ff237901007b6593c181a00390073cf7aed5312cf4007727d0e0f30266d006d41b4f53aed165005d6d8050544ea0f00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,121572,0x7f12d0760ee648500791cabb0dab1c9d007d175eef1aa416d007713e9f946ff85c0079dd6a02e3347fc007394b808ca5690c00773ea05ef9ce137006f7ad18a50fe9e00071d3752b8ce62960063f80adccec418c0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,123173,0x6f2cf8d82c28374006f3faf3826e4f75006f4a478b8fc9f29006963d2714897b4d0069e4e40376a101e006b12377fcd3972e005b37686e85a99a6005f7cce1cd0a70a5006104a7f1d1531e10079f6635266b0bbe007502b8c9d3b08cc0077f4c896e6ffe4f0071e8a6e810c397c00759977e1615aee3006f517fab4079b9f0071eff059d4dd479006b2649d911e7ccd006bfb845219a532a00612e307ec85d4ef0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,125667,0x69e9581b2eafc92006b03a149ba2c2ab000000000000000000063fd89286dd4c480065733268019ca2b000000000000000000055d5219e31ef11a005b88aca239a9a5c0075b277248636985006fbb8d94ba108970073a7680c303d693006d982023242fae400714fbe7ce6c5f0f006b0d8676d4c72a9006d8bb9b98eb5dbf0065bad737805be250067b007e0d00747c005d379bb9d2547340000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,127836,0x658cb4e5a680c370000000000000000000000000000000000005fb42890dbabfa100000000000000000000000000000000000051e3c0e9615ad7f007166598e2b0ce44006b6b124f1a47844006f56d07296b60b90069472bea2d083c7006d09582672d6b680065a14bcfbe7f3c400693191e0f24af1e00613be02d0bb3faa006361cd4cbcc419c0057d56ee44c4a96f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,129802,0x6d1c1e7793700c000671de58d547ea7d006b0b121423a0c9e0063f8b889a8d8e810067926a827d2347f00613489c5613f0e10063bb768c16102dd005b82bb726e73a56005df84428ea35623004f21287bbff179d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling25 : ℕ := 62006399715350664544211725313641084574569588691243921872098
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 69256881126253941461702648555174358773857469766942280296315
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

#print axioms bound25
end Fast.ShareR33K0N26
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
