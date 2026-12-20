import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,60,29⟩
def factors := Factors.ofNum 4280 5233 4452

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d348b37b4161ca1000000000000000000000000000000000000d548b37b4161ca1000000000000000000000000000000000000d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨55,65538,0xd578a6c857dbd2700d54ac456a279cd700d5f6b0e8686c51400d5b990372da9aac00d74ef6c2667c5c100d724c2df69378a800d7bcbd971333f2000d77ec816e3d91b600d92016383ca065800d7ca0ef625a1bad00d91e816735cd56000d1faaa569fa454e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨46,65538,0xd77a5860ad86e6600d77cef65701cdf900d77ea2d90f5d08e00d73e96c6287c23400d74c1ef2582f5e200d753d4c8f23d50e00d302edc68d181e500d504173df83b53900d54afd0838a64e200db7e442d470cef200d75f4b8c1f0dcc200db9ed95af30348b00d77ab1c5665612f00dbb01bccfc7480c00d77fcb84a79c42000db9fd07851cf30000d758b94fdba592000db3ffe96331e31200d57660dacc0609700d70c3cb57fcc81300cd9bd65c8b536eb00d7763e50b8119d500d778d5557aa796700d77a88c919e7bfd00d73aa381e7170cd00d7482bae16ca47b00d74fe184b0d83a700d1ed3fcf34cb7b400d3fbe09cfdc446500d544d618bf4d1dd00d90da1c89312f5400d75bba4d46dbfeb00d9250536977f5c100d776c928309cad600d931b50980802c600d77bb174b226f8e00d926f13aa236da800d754c60b9a407b700d7c58f39f46af1800d57039eb52acd9100d367e0c7623b8b200cd8384ca6a527c6⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨52,69207,0xd7017bb4682160b00d703eae32c95aca0000000000000000000d545179b2e11fa700d5566057461e2b00000000000000000000cfeb602278000d600d19852ce0983ce100db945e9c969a70d00d761ed9879b113700db7511f6b0f2fd900d7417a5ca9d67d700db3ff795e4bd00500d705963bc96d38200d9e68e2aa76b51a00d5619798f0888ef00d915213f4c1bc8c00d30cac29e9cb08700d322e0e8ffcfe5700cb1140874a44a030000000000000000000d5f50d81be0a4f000d5f9dfbb1a412720000000000000000000d538832149c4bac00d549a353f1d4f740000000000000000000cf9d0349ef24cca00d16f3f4668450d500d9200b93930e95a00d75a3d313558cee00d90a8f4586e00bd00d73a0668041397000d7ca94330b7eccb00d5fd2e26bfd5bd300d75e22e70fa5a8700d554c0dc75edec500d58f9843a2c4e5200d1ef1be87f4804c00cf98f03a3ebddd600c96a6abb7f79b48⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨50,76759,0xd500ffb12b66900000000000000000000000000000000000000d31a83ccf7819e3000000000000000000000000000000000000cddc4c57032ec9100db0bf278263e9cb00d5c4920cdeeacfd00d9bc4df4c9162df00d56f480647d5fa000d95079e0447b42400d50382b74c9589900d7bbdce169915d300d328fd18bc71cc600d5a8a812588cea900cf610e2857d296a00cf8e9838428219900c74579973b6c65c000000000000000000000000000000000000d3e3bbe0d6946c0000000000000000000000000000000000000d301ae8f4040f16000000000000000000000000000000000000cd671bb3c57825100d7805d685a3710700d5b20bb3639990c00d73ff22bbb94e8000d55e1fa911f919600d5e62c5fd4920e900d3e8a374bc6453600d5423e0c4aab09100d30fc762be3a3e200d3354d6f5f33e4400cf21b2c2510526600cd1b7535a6bab6200c5938516b77a217⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨177,82371,0xd57d57009ed43e800d395771a43e203700d5285ad55cd397f00d32de04ac6aec7700d39ee12b3ea54a800d17a35e9fc3fe1400d1f36ef546b9a0b00cf6ba511e319e7600cfa542efd83122a00cb24068e1035cf900c94ec2acac077f500c1910717a013061⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨356,86754,0xcde64d29c1e98e200cdf3af4f18a619200cdfc7980ea0ccb100cb5ebcbd77521a500cb9228adbfa008f00cbaf754fb33dbd300c3ac6bd567f46f600c710454bbca6edb00c76aab55fdbb70b00d58cde4632a72ec00d13f2a838d9379900d51ec79d554c48300cfbec5c8704ce4400d36d049ef3ed79200cf013b45e609bfb00d180958cea255ca00cbc20cf19ee8c1900cf0583d69dd9e6d00c7a1fe74ff2f94b00c7189575bbdd08c00bdbea0f91c41c1000cde77c203ad86b400cdf4de459194f6400cdfda87762fba8200cb5fee4907608fa00cb935a394fae7e300cbb0a6db434c32b00c3b4d73887f23ca00c711b67e57a523a00c76c1c8898b9a6b00d3ffea034dbaf3b00d13fd44576effd200d373f9b66e3974500cfbfb70ec8a093e00d1db9dbef2bc37600cf01d2c122812e400cff966a42af030600cbc33e7d2ef736d00cd5d472c17cd5c800c7a36fa79a2dcab00c5622f91651759800bdc43c924cc430d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨410,89812,0xcb3df140223f5f900cb461e375c7cd100000000000000000000c7d48856f569aa200c9097a0a8b1a8880000000000000000000c16bf1e8eef044700c370bb7b8ebd43b00d317580181879f500cdbb1fb9a176d5a00d18611ae4f4042d00cd2b532f33f0c6500cfdf8a706ffd35700cb4bccd4499b80100cdefbbc27fc71a200c91e3958cc129d400cb5f05deacca17100c50506b6780143800c356b2b03f316d200bb19ae41f7862350000000000000000000cb3f55ecd4c482d00cb478664d35a1c60000000000000000000c7d6b5bdc2710c900c90a9cfd64cc5200000000000000000000c16bda679b2e58100c37228d36194f0f00d1693397a3b1ea200cdbcfd8b8fdd70900cffb3d14e5e74e000cd2c9637fb8c62d00cf3904494aedbc200cb4d3764b69290500cd45c26fb2f038700c91f64114aa760900c9d1adacf77b6f300c505e02ece4914d00c1c86ae403b110a00bb00f92dbec9f37⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,91274,0xc79e35a00c573cf000000000000000000000000000000000000c540cdb1048e140000000000000000000000000000000000000bf3850f928e303000cf7116753c4cd9000cb22d38b711575a00cdfb9d5d570217f00c98307bca7881a000cd338c2c6f31bd700c7a67761b0286b700cb3a1a413ac180e00c56320fd7e322f900c7b49982add1b2400c116ab142c4afe600bfa2a453b28242900b72d1b094ce395c000000000000000000000000000000000000c7a08259c2a3a1f000000000000000000000000000000000000c542390ba496624000000000000000000000000000000000000bf347ee6ae5499500cdddca0ab9711c500cb2496cd70caa8500cd4a66cd73bd0c700c9854dd99e9b38200cb91d007122cb7300c7a8cb1e30d1f6300c99cee24453809800c564a350e357d9800c7216b2b3faa93d00c11595ab495572700bf0f93e0fd28e2300b70fc052b9fc878⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨532,92211,0xcf0d1079a59d0cc00c77bd07f127556f00cd6dddd859d0da400c5f2d62da63504d00cbb3b87a10ac66d00c50a1687f121dce00c9aefacf7c661dd00c1a4aa478f5375a00c71591a3448c9be00bd058a372b4311500bf006529859682d00b315c5661c9ec14⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,93476,0xc1247d311f7f73200c12de7a35f1466e00c13416c0168319600bd729679d11373b00bdae128cf4bce7100bdcff74cc35f87600b5f037523ae6a3200b90268a33212db500b9535ec9fc2918400c92c91910f3868200c3d517542f1035800c791e074328a35500c32e0fee1dd507400c5d1f23c33bf4bd00c1384d50668ce3f00c3b9a77ce2110b900bde57940f8a260700c10697df4251bf400b984eb5dc144bb300b901ae6e81547a000afbfc5c3d63290200c1247d311f7f73200c12de7a35f1466e00c13416c0168319600bd729679d11373b00bdae128cf4bce7100bdcff74cc35f87600b5f037523ae6a3200b90268a33212db500b9535ec9fc2918400c92c91910f3868200c3d517542f1035800c791e074328a35500c32e0fee1dd507400c5d1f23c33bf4bd00c1384d50668ce3f00c3b9a77ce2110b900bde57940f8a260700c10697df4251bf400b984eb5dc144bb300b901ae6e81547a000afbfc5c3d632902⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94369,0xbd5d85d0e5219a700bd67e0e75e594200000000000000000000b9d56d27277af8600bb0d689e0cdebc60000000000000000000b37d4d5fde2300900b5631fc47bdf4ab00c566839f336cf6400c116a4458faf3d200c3db46d2aef6fc400bf6408cd576d13e00c3126cf1237481600bd6f1770d5ac7d900c10884b587a4d8d00bb2483e2bdbb5fa00bd58f16a52d732f00b5ef2ef740ef9a000b551da7859b179500ad09bfcb4829b590000000000000000000bd5d85d0e5219a700bd67e0e75e594200000000000000000000b9d56d27277af8600bb0d689e0cdebc60000000000000000000b37d4d5fde2300900b5631fc47bdf4ab00c566839f336cf6400c116a4458faf3d200c3db46d2aef6fc400bf6408cd576d13e00c3126cf1237481600bd6f1770d5ac7d900c10884b587a4d8d00bb2483e2bdbb5fa00bd58f16a52d732f00b5ef2ef740ef9a000b551da7859b179500ad09bfcb4829b59⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨477,94370,0xb9ae681c34961fc000000000000000000000000000000000000b73b0fb7d499a16000000000000000000000000000000000000b13c674061d654a00c1a8641188bb09200bd49d5c6d14ef1800c119d3aaa0b0bd300bba6dc01d9d511600bf47a1fabfb065400b9b806f2bd89c9100bd4029c3255573d00b75fe95e6bd4ac000b9a9afd09d1ceef00b30cf4f6ec428e900b191b39f6552fec00a9221b809955df5000000000000000000000000000000000000b9ae681c34961fc000000000000000000000000000000000000b73b0fb7d499a16000000000000000000000000000000000000b13c674061d654a00c1a8641188bb09200bd49d5c6d14ef1800c119d3aaa0b0bd300bba6dc01d9d511600bf47a1fabfb065400b9b806f2bd89c9100bd4029c3255573d00b75fe95e6bd4ac000b9a9afd09d1ceef00b30cf4f6ec428e900b191b39f6552fec00a9221b809955df5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨581,94204,0xbdf97bdb2c2f90500b98925ec54c350a00bd5017c93e760b200b7f87ad82d438b500bb862ad42e8e59b00b705424f1511e7100b9785de1e0f60dd00b3916532b95c65e00b5dc6e916f121cb00adff434bdaebbe300adb65fe8358048400a513f9f1abd7549⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨327,100068,0xb347854147316a500b3521172d74540e00b358fedbc84904f00af86f70379f181a00afc4f0513e615e600afe84026a83a37b76a7de3821e1fdb8800a9ff22513cbbbe100ab52411bb6983a300bbb99ac6568f0e200b72d60635707cc800bb13a121848a1be00b56a47f6b0d97ca00b92a4a70d9e4b1600b35db71221fe22700b7088fcfce8f6f300affea8815a31bed00b329f20241ba55300ab84dc11cfb1df500ab180efef928ed400a18f6e1863fb637⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨305,101165,0xaf8b9b29893f9f000af97342bd3404550000000000000000000abf4b57fe3b980600ad1eb26fca625ca0000000000000000000a5846008a019fbd00a7614de321ed18c00b90b9e317a2545900b368c5c7a5ca9fa00b74b173d631447100b1ae5c96bf662f500b56554f79dd004900af9f4828818a47300b342b5ebecba06300ad36e4f1757562500af8bfb3201cbbc500a7eec66b73308d900a775699db858924009dfd17951ce47eb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨370,101357,0xabedb2ea5d01c18000000000000000000000000000000000000a952f4456ffc96f000000000000000000000000000000000000a344a11af48bb5b00b544cc75672d65e00afb24e5ffa3691a00b391d71f293adce00af037684d288adb00b1b3d594bbf6f6c00abf889e942eabd700af8de8c6a856a5600a979c858fe4015900abef3a1f04bb61a00a50e61abb6f361800a3c1721bc73dce5009b1a5599de84f0c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨446,101566,0xb190428f2cbc0b400ad0902a2d5e955300afede43a5456b7a00ab3bb2b86745eda00af0a694e7188aa100a9305a8dd8b7b3800abde300dca6148f00a5b4464ae83e53f00a91a7ebae41fab800a108a9ecb505142009ff8b19dc680c67009716df33093a406⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,102622,0xa54fa62e7b0e9d200a55a6b453ea6a0c00a5617e0c319aa2e00a18ab9b2813362f00a1c86ad547edfb300a1eb918be5870687699ead68a315b04f009d01474a9f0047c009d5334ffa68807800adf031f76b528f200a943a6562f31f9400ad2e2f2e17476fa00a77bb6478ef529b00ab3f6c1d6a7c73700a5664fb7cd135a700a9156c53b95e5e600a300efe754e822300a53481fa6b04399009d855914fb984cb009d2966dfbfd657500939b772f2a0baf2⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨278,103421,0xa198bc8596760a800a1a49b5b624616900000000000000000009dffbb11f9658df009f2443bd9e0bdd000000000000000000009793e98bedf5e19009968adfbe77e46200ab2c5855352809f00a583be284607b7500a96bb32afdae92800a3c4e493381ce3e00a780baaeaac8eeb00a1acdfde74e93c000a555744c566959d009f3c7e23485e17d00a19e53b7bd0e7420099f59df30179804009990ea670d1119d00910900f88874faa⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨342,103409,0x9f0189377097afe0000000000000000000000000000000000009b5e1daf30f8733000000000000000000000000000000000000955480a81335f9100a76dfa35a97f99d00a1d555322bb1bae00a5bc146b134a47000a1131e738c133ba00a3d91b26bb3abce009f071d0ff20dabe00a1a9500947bfdbc009b8543f4aa3761a009f0607eb03bbb08009716d41c0f2c6450095e8ae143c8072d008d2a0450c124fea⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103484,0xa3c601339d89e63009f20a28c438fc5600a31314c8e6748d5009d51d694c68b18600a123eae5e8744a6009b40de44d756ba0009f026138cd38d3b0097c78ea734391d1009b2f0603492f2f80093173e912b921020093153a33316feb1008914fce638d5f44⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104125,0x97696ea0beb66ae0097744d61699334f00977b8e7320258040093af73cdfa100330093ed95c3a4250d20095085addaed7688008d066fe24c40f71008f241b9ff4f6dd2008f74b75f7ac7cd000a117549b2022b43009b6249756b829c9009f4f8ca6ed92f9c00999a21409a93546009d5ee316d70f8310097805c4253e041c009b2e8c9e64f925a009513645f89f2f2800975257f43094647008fa7d7805a7cf7d008f2bd7a058dfb76008599af75330f57f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104358,0x93ab78f71c270b00093b7c3a97e980cc00000000000000000009109d6cd086b2ae00912f75fd30704d400000000000000000008940de70a17b85e008b63bf594b16d68009d45c5d3e23018500979c242285be959009b86772397eddd70095dca0ba2e6934200999983daab88a900093c031baaad30d3009768862fae6fc84009148193f86148f00093b0953fe5f9daa008bf653eb87730af008b0a6568e4ae14a007d79e8207b130a5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104153,0x8ff18e4ed640dbe0000000000000000000000000000000000008d433deb8883b2100000000000000000000000000000000000085605f3f3052c3e0099707e9eb42b4fe0093d2073206eb0910097bab30b253f29d00930e51211b588080095d1bd4daca9aa0008ffcd4088896c9100939a52dbcca6fd8008d6b6c4c27e2d45008fde99763f725790087b03a970ec922300830d7bca26b25120075f2fa5c75bb7b3⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104485,0x959f3fd44252d7e009106364512f19ad0093ef96e6a35ee33008f2d6fffba3ac090093004009d82945d008d13f55e31261be008faf3d141171afc008963a929b35c7a5008bb4c330c9a067500819dd731521b6230079cb9ba1d173adf00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106384,0x87ea8a7f727a4830089020793a158bde00890940fb67ec65000839d481210d798a00850b3ae19a5debb0085290f295bb8b7d0077ff5bd5023b589007d38a84e9466f97007dac050be1cf9e80091c4020cf7ba3b8008d1b44d5e40695600910707582da84ad008b3b83c5a658b76008f02ea117b7d6d400890e2d211da0198008b8bebdb5c2e20e00853be76543d773d008736fd21b2853db007df0389cd3725f50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109036,0x83d08519826c4350083e70246bfb7f5900000000000000000007f7c75a139fb313007ff065050e158e0000000000000000000073812d543b69f76007942671060d6344008dc99a9ae1a37a800891bc92b56c8a09008d03242a09caea40087329b7ba261d6f0089ed0c99e8c66b20083f5ed79ebc110b00876fdedf5d3b9f300811bebecf1925b600833a81ea80377e00079ffb00fbc7a5200000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110917,0x7fb9c12f07485d80000000000000000000000000000000000007b8d42e1c2f8b3b0000000000000000000000000000000000006f8d2ebc18ce4110089b6ac909933d0a00850e0c6131857bc0087e8602a02acfcb00831e88d152a21f40085c84977dc032b0007fcaf39d15c45b2008351464460f96cd007bf556fc9a90f9a007f2b6f9503f22cc0075816cc6314fa830000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112181,0x8596b17f19b8ff3007ff2439cc1ebab20083bf1cb6341ecc2007f049c22f8544b200819a0712d4ea2d8007b9610568d87494007f249ff5f6392c900778a8c76479239b0079da5f719ae9347006bdad297d6383810000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 908775369783201910729113933607232979882179825117743317290885555

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
