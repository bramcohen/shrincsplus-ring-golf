import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K0N23

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,23,32⟩
def factors := Factors.ofNum 5673 11177 6407

private def p32 : Recipe := ⟨0,65537,0xd1b6c9f9296f65100d15f07fa878c50d00d3b6c9f9296f65100d35f07fa878c50d00d5b6c9f9296f65100d55f07fa878c50d00d7b6c9f9296f65100d75f07fa878c50d00d9b6c9f9296f65100d95f07fa878c50d00dbb6c9f9296f65100d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨852,65538,0xd7ea41ec0d8c71f00d7ebcf69e016cb100d7ecd47980aa59300d90dcd3fb43cc5000d91401aa1aec15f00d9178ab8d6dc43900d7230d7c164672300d787285c2449a1900d7bd7d60199c71b00db46d8218dc1c2200d73b1f993295db600dba25fa4700842300d791a88158ac40b00dd04cb3d6de453800d7ed8655715117f00dd35c631feccb8600d919c90a0266a3b00dd45095abccdce700d7debdcf013efb500db9a25eb48e4d9500cf5411a5d292e1000d7ec32f16e872e800d7edc06f411187a00d7eec57ee1a515b00d90f00f6989d02f00d9153560ff4c53f00d918be6fbb3c81600d725c0ac4ac069b00d789db8c58c399100d7c030904e1669200d9e768dbd01b7a900d73c3b84e4c5ddb00db383e4ee43be4000d79325e957b944400db85bbf5e86c73100d7ef775ad24bd4800dbcf78a336af84300d91afcc0e6c6e1800dbe3c21c3dc9cc700d7e170ff35b8f2e00db19950b5f1187c00cf7a458b505ff7c⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨987,65538,0xd7c41a5e81a25ba00d7c715db8b6d55a0000000000000000000d75199e72d0446500d75e7c5b526ab530000000000000000000d30df213f3d4a6300d3c5ab933c84adc00dd104a041e342e100d7ebd2926d85cb400dd15377ae8a496c00d7ef3685bf3856100dd0a354d9cd29f900d7c91fae6f350ce00dbcc5a126bb513000d766c68b336437c00db2c2d9ee26420600d5265ab277e9a7b00d36e9909c68aa4200cb120f11ca424080000000000000000000d7c850c5e8c5f7700d7cb4f228948eab0000000000000000000d75572dae82371600d76261a4c368d260000000000000000000d317d7ae07c3a4400d3d0661323037a200db9bb762a7d60b800d7efb44b7b1011f00dba41b66a37dd4e00d7f3604918040b000db9465793fde88d00d7cd5aea93e579300db5edb8288a3a7e00d76ab3a86974a1200d9c9757ecfe041200d52bf91833fd18b00d30924c7c5f908e00c9f59593f22cbc0⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨438,72574,0xd5e3b94d5b1314c000000000000000000000000000000000000d512c8300464426000000000000000000000000000000000000cf5d5e3403da24200dbbb42d084cb8cf00d77da148f847a8800db832ce7833dccb00d746c14581de62c00db350169be4457300d5e7e0ab1b1126200d9a8c8569d4732100d51ffea225dbe7200d793b7b49e6e72c00d12fc60ecfe1a0800cf4548e230281e400c57594cad27bfec000000000000000000000000000000000000d5eb81a80d9b265000000000000000000000000000000000000d51800eb4cf32f2000000000000000000000000000000000000cf67940b1b914c300db524d9ff1a678f00d782c732088c29d00db289f345282dd100d74b7ab7175488900d9db261755de58700d5efb216a3ceb8200d94857d388f40a800d52554d8c35546c00d73934388b5783e00d13647e2942e19400cde3f7e808792af00c572f2d5c6af3ff⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨660,80132,0xd968be694cd52c700d58cbba2e8f1cf300d91c8717eefee2400d52f52c7567aa2e00d7903f28ecc8c7d00d385035fcb23f3a00d5d77f40e0d398c00d17672349c3856400d3649b9bfb94f9300cbedd20b448afa600c982ed082e02ab800c11209c8c8ddb71⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨714,86109,0xcfd7266a4b4b80600cfe4ea6b780b68f00cfedf4e29dc16ba00cd36f8d3547efe800cd6bebc57f566cd00cd8a1731dbb61402cc3b4a9f82da22a200c7823022843d3ab00c90d86de261ed9b00d7849113cc5077000d33991dd125a9ee00d719f30575fc76500d1b7ec9a58b855000d5652086d3316f300cff41db70acf74900d36dd40ed3c96ef00cd9d3c33c50e28c00cfbc6e238a058d600c93c4de9952cd1800c5a2734c4fea8fa00bd3760acb45dbae00cfd89b8f8d2463600cfe65f90b9e44be00cfef6a07df9a4ea00cd386f698c0e93200cd6d625bb6e601700cd8b8dc81345a892cc3c82984a64e7f800c7854659d6b604600c90f11f9cf5b3e900d72c198a464f00f00d33a55cc945a5ea00d5b6182fadaabe200d1b90e1f82590af00d516e6a35d16be200cff592dc4ca857800d3209c7fbfd046600cd9eb2c9fc9dbd500cf670d88b73357d00c93dd9053e6936500c54b7b69aa3020100bd3ae5f2832493c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨777,90578,0xcd16c40498938c100cd1ed6cd438aded0000000000000000000c96ac495e7f27ac00c9a70507ea6f4ad0000000000000000000c1336b5e4193a6700c3bfabc9d20002b00d505b0fa7572aea00cf9de252b140ce800d36884012875ea500cf12ccc5fca514d00d1af1b6bd0e3e6800cd2474658ea46b600cfa657dcbd8122900c9cf3199b18477d00cd09467198e7a4e00c55a790bd88b75b00c1de526ebbecbdf00b95356a28e3df3e0000000000000000000cd1893c66c1dc3400cd20aadf98f09570000000000000000000c96e03ecaafe20f00c9aa626690218610000000000000000000c1411a4690ba0b400c3c655820fea4a100d395aafaddf684f00cfa0124ce9ec29f00d3192fd78231f5e00cf1457237e8303000d151d37699a24bb00cd264b68625951d00cf4db8d71d8d8f200c9d2a206cc0b67d00cba9497428cfae200c55e1863352d56300c17bc0dccecd04000b957ecd2fcba49a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨824,93117,0xc943b745f0c26fe000000000000000000000000000000000000c5b803dfe019dec000000000000000000000000000000000000bdd9f907a696c4b00d13e54b6c4c279600cbf1c80d1bcbdd700cfaac0a011004a400cb415e73140126e00cdefec509d1d62100c94b509eb1c5adf00cbd98b39a83dd4d00c5f5ba5d242bfcb00c92136751d6dc8400c12ad0ddcdf58e500bdfc628622c7f0800b523b0cf1761e4c000000000000000000000000000000000000c9470a5a2a744fd000000000000000000000000000000000000c5bddd1e0de1733000000000000000000000000000000000000bdef87e775c3cc900cfee7032d95d81100cbf6090e466431b00cf4d8463f8817f600cb4449207c5950600cd8543ba942d18f00c94eacb81fac38100cb768a394753f3f00c5fbd375d30246500c7cf61b4a37ab8000c130bfddf5bd73900bd960faad77717f00b52a876bdb07022⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨896,94752,0xcd1ccaf0ca6f1b400c91fcd07c39354200cb78fab7647dd9d00c76c01d4cbf00c400c9ac2efede0ba7900c56a4d269938c5300c7894ff5bc6b39300c1f451a16eebb4000c3b379269cef6d500bb71f0ef6f4ee1200b967e2c382e7d6e00af682f3e3c6d064⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨698,96669,0xc15052e8933b04600c15d24ef70dc0f900c165907a0630f8f00bd55f0b318e2acf00bd9cb03cf5acb3e00bdc4fff218551062cb3911a05b0a109800b72fb692b7f64e600b7a23b280d9ced000c996f4ca8e9656800c5393e92b6062e300c904fc11172314a00c3804440c485da700c71b22de1edac6400c16b4d085447f0900c3e013ce588e14100bdde9476491f98700bfb44873db7a3c300b7e85126426998f00b5635195bd5daba00abcfc9e8245db7c00c154f4417b3a60300c161c64858db6b600c16a31d2ee3054b00bd5d6969b16360800bda428f38e2d67600bdcc78a8b0d5c3f2cb3d00080d72be6400b7399e8eee6b80900b7ac232444121f200cd04e154897fe7d00c53c85e5d2e273500cb4e9c0d096202100c384803e957e74d00c96b029c381f0de00c16fee613c474c600c733c1325b4cb4800bde60d2ce1a04c000c317ae2225464fe00b7f2392278decb100b7c78e41b36170400abe3a736adcc629⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨852,98442,0xbd4f94d4f39b13300bd5c3feb514f5490000000000000000000b95ba9f87817a5700b9a645964a7d5080000000000000000000b1173a133f9f83f00b369af27a2f6b5200c5a3d87029463ad00c140aeadad2eaa400c5086091767aa7a00bf81e759cc3dcfe00c319af110dbea8900bd651860d28c6fa00bfde02a29c976d600b9d83547eea42b700bbe49e0bd46c92c00b51212869f8622b00b18b89499b77e2d00a906d1bb78431510000000000000000000bd598c273639aa400bd6652a6cfb61870000000000000000000b96b974f9fbe5d100b9b6cc454a205d5000000000000000002cb17e43cd761a45b00b38656bb0ef354200c90d249386b581300c147f7e22f0009c00c752f58f7f9f11b00bf8b522e8a61b1200c56925ec255749b00bd6f3dc91c4401100c3326df8761a22b00b9e91d4548126a100bf36aa40dd60c9e00b52155577ec84aa00b3fb1e6c574b9cf00a9373c9074fa566⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1009,99220,0xb957683d339e9be000000000000000000000000000000000000b589fc7d1baaea0000000000000000000000000000000000000ada758eeb6005d600c1a45a76f0dbceb00bd3ffd050aa13c800c106fdaa5d569ab00bb7ee53952fc6e600bf176f0a64d2b2700b961ba042ec574500bbde63da2aae97f00b5d13cda9f0653700b7fbd535e59cb1300afe88ca201a487500ada465dabc8357600a3d57244d168b5a000000000000000000000000000000000000b9682b967d7db85000000000000000000000000000000000000b5a5f1b48c75e01000000000000000000000000000000000000af1d694e1804e8f00c50d77ee174f28900bd4c09d000ece0400c3512e89c4db61400bb8e8e3043bb52f00c16643659b7402900b972b0731f71aa400bf32ac4aaf3484700b5ee6f974103dcb00bb458c21d8fd7eb00b11119c804aa6d400b10d7f3b44b0c2500a529dc7930de98f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1308,99492,0xc10b4568f4e17b300b94ee6c5ddbca8700bf4d72fa718172600b7918f1a3583aae00bd608098da40b8a00b573d00157d094300bb2929c0c1ce7d800b1d9b9fe0ba009d00b72b9e16692708b00aba74e9a79ba76200abdcee24c35da6d009fd28be934124be⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨758,127166,0xb3889652e62e3d200b39a109e90eaeb900b3a58b35710ca4e00af370b17824cea300af774b0b61ad28b00af9be6dd0c66d0b2ca537468ed162bde00a7d8e9ff05a55ae00a94733862d563af00bf331777ede754800b94a9c310e53a0200bd2b7b5f5fab63900b7329d55864838e00b9e786789c41aaa00b3ad5d40004a0cc00b73967c8c5833f100afb321e23de0d1000b1cef4879c14cf300a97ebccca5b90df00a7363e6a5f733a7009d10ebb574afe10⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨262,123305,0xaf722bbae12f65000af81eabb82517a60000000000000000000ab3af0a5a03220e00ab7ebc68dbd7d0c0000000000000000000a19647747357a9400a510c215791b9b400bb07e703832436600b51af68bb081e1000b9095d70bbd754000b30f2351dc64bbd00b5c1533e581767f00af8ceff5c8c964000b33317852152f9e00abac1c8c5f0c30400af03257d4928dc200a5a3b78e9f4615000a3410d07980338a009925148bb88bf1c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨300,120928,0xab725d727c6809f000000000000000000000000000000000000a7619a3e16c21e40000000000000000000000000000000000009f27aa440b12ed900b5df3434c09bad400b10182a3384030400b3ec3d55dec8b0e00adf985b9f9d3d0c00b1acfff0702753000ab7e73b9f5fc23d00af2fc062204e93600a7a24c6dad5012700ab0d396982c9de900a168208feda4f8f009f4c860b03ece6f0093f5f5c72293fab⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨339,119683,0xb1c8b3609a25f2300abe98bc4305b22c00afd9b96ffd1ae1400a9e552faea35a4e00ada02175e51f4e900a770aa7576a976b00ab2406bd9bf1fba00a37b695ee626fc600a5e6b57c670e8b2009bac278fd2217ee009b1fc41b00e782f008f24ff7ffb89782⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨278,120206,0xa33b8c4f0918c3300a34897fd8703df400a3512965cf9e73a009df5c32b260d7a4009f308847e8f63bb009f4f1a1fa7e0a402c93ab5ffbb504558009758417ebc3f53e0097dccb4abdf742400adbc6fe586dd50200a7d7afce3ad693e00abc918f832bd16300a5ce06b82cbcadc00a98947e0da3a9d700a356ffc05e7f31600a706ccf8971417d009f62801f72e224100a1778fff5ec12d2009916f44e161465e0095ae573d04be471008b8093f48621b09⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨221,121119,0x9f2d756b97c96e1009f39bb8294c0e9b000000000000000000099edde28365abf6009b2ed6263611443000000000000000002c912b481efa0eed3009391d4370f38ef600a9a8f95162f88ed00a3be97ba30f01b600a7b23d452dbb39100a1b2e9bbc8e585d00a574e3c25b2cb9c009f4250202cca8ac00a1fc361cf0ee8b9009b5446cc7778719009d9966535bb460300953421ce77c68bb0091ebd067dca98350087ad8b76f4ef65e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨254,121326,0x9b2b41f8aca76ef0000000000000000000000000000000000009711397c4d8bcb90000000000000000000000000000000000008dbc0bce48fa2c000a595eb1701be023009fa80593aaf63ce00a39ecb40193a4ef009d9d9ccda29181500a16620c22b69fb8009b34e200baa6e77009df029e5a15c3cf009745ec0ea311ac70099a563bf67ec1b100910b6284098f250008f02a2327af337b00837845c7e0e685c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨283,121415,0xa187e2a3f6d2266009b96c823bd82f9d009f901a8d2ca376a00998c736829fb2ec009d589ec714f9e0100972655f259008a70099d70312042368200932417cddbb537900957c65d0ab09292008b44f8790e837700089c7228ada4dd46007dc75664462ecc4⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨203,122443,0x91f31a86666a9a1009303f7999e8dc3900930acec63a978c6008d849cca2e4ed44008dd738510a2555f008f0324f1c4baffb2c835462c8caf26e3008709515072b866100876dea2221b74d6009d7b96c2a6468d9009785fb9f9f76129009b7efac816663f70095766534400d61c009942785e87a05fa00930f77d66e81d600095a4de79e22c175008f12140ec1db8f1009127635218f65fa0087ab7b12abaed850085600135ca84ffa007b37306308a25c6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨155,123332,0x8ddbed369b20c4c008def6a40cacc72000000000000000000008980eef1e3ba7cb0089d731ad85ef426000000000000000002c7fe57595285f5be008339c4b5413a753009967521e12b8b7100936e3a8203af0540097688984a4fe95e00915e18d55e9053a00952fd297a3d3029008dfd0a8f8d03903009196b984772bde2008b087acebc6d311008d439a347d077cc0083dd48ca1ac7b6b008198f0912081af900775f5b2f7adfd7c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨194,123284,0x89d94da18434b2e00000000000000000000000000000000000085ac97e711eef630000000000000000000000000000000000007d6a47c43fde2a70095547633a2dde65008f59c87756e1f9f0093567806e0afdeb008d4c074d705825c009123298afa7e46d0089e88b05f31a9de008d8df50578ede240085fe1b5f6b79a4a00894f41b3165c44f007fa51a5cc77d4c9007daff69a41ae97c00733708554eacacd⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,123092,0x91472fc73df7f15008b4afda954139ee008f49a1dc143e63000893e656cd7f347a008d186e366a54afb0085d368f2c93e52900897b84409b63f810081cd7be9712de7c008531a99bf8a61ef007b099bfd15ecbec007973a4bc69fe818006d82426b1854a11⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,123662,0x818c2a74233213500819c001987a94780081a6914ca03714d007d36bfb14ff0bd2007d75b096a91cc81007d99458aa25d3460071a06e826d01be600759a2cbb3de563e007719c2808f9f593008d376e9dd5c14a4008739edd2a20e0ea008b36cf90621af6800852a1e0fcd4373400890361dbcb1ce550081ad90c4686b10200855019e6a4a0ba2007dafa2135d4726c007fd7c7c5146cefb00774a638ebb5e2c600732b4dc2e4105f200633453985eb8fe0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,124192,0x7d6de325b8623fc007d7ce0d5d3e89f000000000000000000007921c304884df0e00796459d5d47b1a000000000000000000006d37673d809a14b007197dae2d21273f00891cd80a905140000831e34216e40b1700871b4ce3a48bb2100810f26f67ccc1990083d9904e2101880007d873a65c52dfc90081398a51afbc8ca007990369af954309007be5f44e3f4614f00734a2cba4d0858d00691d571ce9cecfc00595fda09b391c96⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,124084,0x795c5d6eda78f18000000000000000000000000000000000000752a67089cd415000000000000000000000000000000000000069325acc7ec5e67008503de9007facb3007f0533b4a3c2ea3008302fa15ca901e0007bf070d144ad6c2007fb31dc7cb38d77007967cf810034df4007d22e3825db29ed007568db9d32929630077cd6347e69c677006dda363d5c202ac005d8a9fd394c225b00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,124149,0x7fdafab3314a2580079dd4e43462a76e007dd8641132563760077c411f426976cf007b8994693333ef20075422a6429207920077fe4b5bdda62f800712221a7924a550007369a4e185f41470065640a376581a560000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,125666,0x6fd7ca2109fab41006ff594a0a2cb895007103396347ee2c1006b0e9e22ab1d36d006b71782ecdfbef3006ba222d30eb67dc005bb7f0120606e2c00610cfd28f3e1afa0061703d179bfd205007baa5f3fa9a7b7f0075aa2fec07c8af00079a04647d31e47e007389cda576071c400774c74edcbe4d6e007108f8897ec457c0073883209af7ab09006bc0e198117c536006d852059a8161a50061aaea194d8c1900000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,128043,0x6b7c164f2ecd473006b93b55f2e9b0bc0000000000000000000657f770d530fc29006718beab7fab8e60000000000000000000574b61397f31292005d155f7a1389a9900776b644dd3a47e40071683d4bd9a4a0300755b67bb40d4020006f44ebe4661655700730db536a06c959006ba354be36baab3006f369f4edd94ddd00674f83ea082337e0069489ce373f1f67005db838891b70c8e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,130107,0x6731d7296185da90000000000000000000000000000000000006144ce7a332d25c0000000000000000000000000000000000005355b55ef46a6cb0073286806c13bd54006d23bf5de0bd51c0071167d8d39fb315006b020a006c5434d006da6a47fdeb6157006741fc5f2b281fd0069dbf92dc67afa90061da050df8ab15f00650ae45e11500b700594b97cef5a3e000000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,132035,0x6dd1bc8f795a0560067c7648e3c88790006bae2e7644baf2100658ab84a4506ee500693dd13e61254ec0061d80b7d3f76f040065565b87a0cab82005d1df7dc8515591005f79dfe59a071a4004f9881304ce22390000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling23 : ℕ := 76506500048222480226027734845560147345378644472239236987295
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

#print axioms bound23
end Fast.ShareR32K0N23
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
