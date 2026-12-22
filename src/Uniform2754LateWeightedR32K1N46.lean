import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K1N46

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,46,32⟩
def factors := Factors.ofNum 4819 7952 5340

private def p32 : Recipe := ⟨0,65537,0xd1382e663065f9500cff37d704d6ff5600d3382e663065f9500d1f37d704d6ff5600d5382e663065f9500d3f37d704d6ff5600d7382e663065f9500d5f37d704d6ff5600d9382e663065f9500d7f37d704d6ff5600db382e663065f9500d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨218,65538,0xd77b619f50f927600d77c7c6c0ac51a500d77d3628240dcf700d7b46fa7eca81a200d7bd43d8fd3341e00d7c24bac8a4e1a200d72d0072e48843300d77438f8d45852a00d79ae0b1cd7588b00d9e892e7004fd5200d5d7ed09cfbc94900db3c03184a3609e00d7305639fe1b4d100db90ff8bfb4781400d77db4b257921df00dbeba58e8bb8f0f00d7c57ce1e660fd000dd145456e67a1b700d7b288f587a0c0100dbae1c59365fec300d142d7ee710b9f700d77b212e84befbb00d77c3bfb3e8aeeb00d77cf5b757d3a3d00d7b41f1cd6b01d800d7bcf34de73b45300d7c1fb2174561d700d72ca1b4213dcbc00d773da3a110ddb300d79a81f30a2b11500d903106272e5e3500d5d7a178a62a41f00d94f590a3863c9d00d73024613fbc3c400d9a9d6bb5ac861f00d77d74418b57f2400db0525608ad266c00d7c52c56d06900600db23d630c1a0ecc00d7b22a36c45648b00d9a5dd83be2438800d13fc59bab1c949⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨320,65538,0xd78d8e9a357eede00d78fdb0e62b04e60000000000000000000d73c1f5ff052ea800d746579e7eabc7e0000000000000000000d3653b7282a91bf00d502703d620617c00dbc1d0ccb7cc6c900d79866d282b9f6700dbd37715e4b0b0400d7a4823f7714f4b00dbcdd2349d64dc200d7916d265e1d6ba00dba05abbb5a43f900d74ce8808ee27f400db256fcd9110d7400d53b54357cfe6de00d5808904c73b8d900cd8ef0c8895ec250000000000000000000d78c9dfe15e982b00d78eea12e3ec2230000000000000000000d73ab00e6c6f10e00d744e6afb817e170000000000000000000d35b6b38a30261300d3faf312035266000d9e359e61fe1c2c00d797cefa8b748c000d9f744ee7c928b400d7a3cb5c2402a3900d9f235863b94f7100d7907be9e572be100d9c27aad63f938e00d74b768b8acab5b00d93d337fd232a4a00d5365492fde129f00d38cc15b03c6f3300cd1c39f8b1f157a⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨217,71254,0xd5e0300cdc14fa6000000000000000000000000000000000000d527f46e21e0531000000000000000000000000000000000000d121f2c199d145000db98458cf5e935e00d761da810e268ed00db6d0204c16fa1200d736da10001ec8800db2d34689e69b2900d5e3c6a6f4c28e500d9b4598f0b736b300d533aa1dc4d3afb00d7cf5d37be261ab00d19dae40b5b45ae00d1d16789730f68200c93fe928fce0c6c000000000000000000000000000000000000d5daec0e0880728000000000000000000000000000000000000d5215849bab75a9000000000000000000000000000000000000d1053504bd7ea8500d9bacaa8e3fcdfc00d7601ef61e184fa00d98d35718b6add500d734bd5c02acc4500d948cbdd29cdf2300d5de80aff7b5f5600d7de73d265c93e100d52d040d1e2c42700d5fcdd2a6e0fa8700d17ff3435dc94bf00cfe73b24b6215c900c7f7d0cb78d3fc1⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨332,78506,0xd905656199654d000d58ab400de61ff200d7a853ff82b57c600d535e410a88a6db00d737b6e4a33e35b00d39fa3bf2bd8d0100d58a3bc1a26a3b100d1b316c3df57ab100d35b8e6d408abf600cd8c3666b5f79ea00cbc6a30f6bcc25f00c3d1319b988693a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨406,84049,0xd11dc485883bc8700d1251f204d7257100d129f391280eb5f00cdb50ec8623410700cdf294ff77c7cf100cf0ad1a0b9274295ac70561514ae9bfb00c95d2d56ebba68000c9d7d3d6a6251f200d7a6d5b53af90e900d358601b0c477f400d73bee1e3a123f000d1f3986a5d4136500d5a296aaba5c80d00d12d3df2250d0d100d3ce3107402b1b500cf15f0ffb80056c00d14dcf0b419f02800cb1171fd95ff04400c93eaf16da3776b00bffc29d655696c600d11da48910d57ef00d124ff23d60c0d900d129d394b0a86c800cdb4ca5e714b19300cdf2509586ded7e00cf0aaf6bc0b2c705ac7044f00c38f65f00c95cd314c0ec8e400c9d779947b5745500d5cfe033df01d7100d3583f5aa498b5400d55c6adc420708d00d1f367ddba69db300d3cfa48c644f3b900d12d1df5ada6c3a00d30200f93c66c8d00cf15cecabf8bdb200cf79fe8103022b000cb1144dc809817600c75aec01c9f4cd500bffaee28827f796⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨476,87933,0xcd8173d80e7c7ce00cd8addc6933dbfb0000000000000000000cb2548dfa6107f300cb4b532bb4bae430000000000000000000c3a088c2087a8e200c5c3d0c52955db600d53dbfecd44a8fe00cffc73a95ab3a5b00d3c598660115e8500cf5fa3349f150b200d31e223cb9ec48d00cd91672cb83055600d13023b348108be00cb64975b3b6a79000cdba573a36c19ef00c74802d3ed22e1f00c57b8327b24860d00bd26f5ea74971a50000000000000000000cd80decbfa0733200cd8a47fd23378760000000000000000000cb24688361e83ec00cb4a701163a365c0000000000000000000c39467ce3fc459a00c5bfcaad1e8dd2b00d35db2e94aef5ff00cffc004bc2eda6e00d1f5f0eea301dd000cf5f44d3d0d152600d13dd88f006bd6b00cd90d0e2461601400cf540a6f9153f2c00cb63b2836b5348800cbf2e9aab6dbbee00c745f7460ba0c7f00c3ad052cdedb6b900bd1207995da5227⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨519,90103,0xc9fa59269759007000000000000000000000000000000000000c78b60819aa3278000000000000000000000000000000000000c158baa4be8aa6600d1b3cda1eb8d9af00cd594d98e9926d200d12fa86a2af77af00cbd1e3d958ab78100cf752599a48bdfb00cb02148d65dc38b00cd8189eb0eb553d00c7b59bb6e144eae00cb0be899a8e500200c34963bf33131d600c1b67e4cd72e78300b92f166f934385e000000000000000000000000000000000000c9f874cd5447dd7000000000000000000000000000000000000c788a034ad260a6000000000000000000000000000000000000c14b465a963039000cfe0710a63b3a4600cd589c261eb172e00cf509e859743c1e00cbd0b53ba02c79100cd9f2ccbd17523300cb01210e95a42f300cbafae279e7582c00c7b2ce07f16fa3400c92e96cb51b44df00c3433df8544b5c400bff311dd1558d6600b90d1ba70866406⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨546,91680,0xcd389cb349cbb6200c9bbdabdf1193a700cbaddf3155a331300c924b5c0678036300cb01eaa8ec941e200c737e2a7342960900c9003aac94927bf00c3e405773179f5200c545d538383798200bf056e65d984da200bd05e417fdc3c3f00b3beb8df60cf36d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨408,93617,0xc349954f8f6f79500c3549ea0a5bf35500c35bde36fa5988100bf884f5c067390500bfccc0ed8d77ff900bff3c07a8623d275ab783a8a28ef5c4a00b9db0536218531b00bb3e70256669d0900cb5b938a2f4636600c70f1677ac3b75000c9cecc783b53b3500c55b17a83e0f91e00c9095a1ca0b267600c360ce69f5e919c00c5e9e29ca36ee3700c1063fd7478474e00c30d1adb9739ce900bb6ff774067aa6a00b99220dc43e503200b132ef0a30f2c1100c3503164f18fdce00c35b3ab607df98d00c3627a4c5c79eba00bf93d286159a2ec00bfd844179c9e9df00bfff43a4954a70d5ab7c1e535758085900b9ef868caeb211900bb48b0d0ad0040700cd905b91cb33ffc00c7138f92f3abe7d00cd0a89e27eab04a00c560f0dfc7a642800cb31a5abb9997ee00c3676a7f58097d500c91a237316602d200c10c016c4f17c4200c535f84fafd0b5e00bb7a381f4d1116800bbcf3199b6b469f00b14d3edd9cdf7a5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨753,95201,0xbf7589ca67a751500bf815ebe7129d600000000000000000000bbd1535189c96c900bd0f37936ad68120000000000000000000b52fcd69384111500b739e131f43083400c792d2a2f9174d000c337fef42483cf300c707e51dce8f50400c188fc77cce60f900c52a7bbe78ae01c00bf899daa85994e500c31563b650c66c600bd28efbdc5f154900bf4f9db3ab0e4c500b7c1f62613d38cb00b5faf29b550e8a600ad745a715badd2d0000000000000000000bf85d0ec1bf88f900bf91cd013fb63920000000000000000000bbeeae509c8b0a400bd1e5b363a3cd1e0000000000000000000b57e335aba4a02e00b75c65da17ff82f00c9cffe5f78aab6f00c342ea04d22be2300c92ff808b54d53600c1977b24cc6d1f600c757cf4905416e200bf9a2695e9dc78f00c53f833aa04a8e200bd385e57e15962f00c18294c653a818200b7e6699445475de00b923f71955cc8fd00add59d1e2fa5e8f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨847,95679,0xbbb2cb69fd7a8ca000000000000000000000000000000000000b928ed071f84a7c000000000000000000000000000000000000b1f36c051e5b55900c3c7ecb394eae3500bf6061087d006f400c329bb58b4cf30700bdbaff835070a2200c1513e0eec921a700bbbd61379927ace00bf3ce4ff5dd497800b9507137d6d871300bb8a30b832d3eec00b3cd1a2cd814bda00b328edc29b2437200a97f82511e563f8000000000000000000000000000000000000bbd25e7bce4ded1000000000000000000000000000000000000b946cec16e3c722000000000000000000000000000000000000b343dd5187cc78d00c7069462ad1407400bf74a870d34604800c556f1abcd4427000bdd666d36cb9e7600c384745b70beca400bbdd457bb36e31d00c16d0445a5343fb00b96f66eb4a69fd700bdc60cde2b8bdd900b50cae91493812e00b55604dd887357000ab062bfb880fe60⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨981,95733,0xc32866d863e0df800bbaffc43828f06f00c182cc73f8f0fa700bb113b76083340c00bfb4d5e4cd93f4b00b91539b0b156b3b00bd9507f9930287700b59eb0b50acf59f00b9df7cd58bcb01400b106c6359ef4b2200b15f0981b2d650000a700dfc93e788c8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨554,108651,0xb5bfd57b3026eb900b5cfcf396bde5ac00b5da4d4026dd3c800b1e2a1628f87b6400b319e63b2804dc000b331060c65316bc5aa9feb5b9908827200ad1af5d413e7d5800ad7aa98372a2ff800bf88bc4f0f0f7ec00b9f1eb5137b5cae00bdc36f56c6f25bb00b912e5f82a4c3a500bbbe9e9568f3b8400b5e17338e9a9a1100b9698b1c80f779800b33fb28d5ecb9a600b571baa4908a3f300adb53b864d0a7c300ad1c200983c588b00a3567c5da7db293⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨290,107477,0xb1fabe52e28244c00b30598d77434c7b0000000000000000000af24469003a7b7d00af52b1d527d14600000000000000000000a7748ff57f2333400a96e47af3f752a500bba89c0dc2e1ff200b70ad8b983a87d300b9edc243c11ba8600b52a8eba17de8cb00b7f1ab1b010ad7300b30b55ac5f13c4e00b5a22f4c9903c7b00af71a34aa33dcdf00b1d6d70d685207900ab07cca4cdc824100a951640a2d87b63009f875c5412c35f9⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨314,106561,0xaf2ac11c016abf3000000000000000000000000000000000000ab77eddbe0fae8f000000000000000000000000000000000000a524828435aeb7700b7d99117048ea0c00b3289e9bdf486e700b71623caf3a82e600b14fd4dc17ab7df00b51c94fc95c8df000af32037cb74622100b1e6fd18303358100aba81fe7eafffe800af166390bef145d00a7095b645a519c800a58359ce1978ef8009b9333ddd235cf5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨408,106259,0xb50fcdd7cc089a700af525664069d4f600b33fd6f47effea500ad7f8565bf7c1c400b146978040eb07600ab5b456f406bede00af127f7c9e2466200a7c89b2d128912800ab267596a81009900a1c6b342099239400a17fcd08d201d550097619459788ed1c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨315,107248,0xa763667c930d18a00a76fb05ba14bc8c00a777c279ea0e2af00a3762bff8dc22b000a3b6bd23105885c00a3db8736f6c05965a9b57a515a10fdc3009d9b07cff41e920009f13e4a1ee5f35600b13b0e164efe49600ab82db438d109fa00af6e08ff4c8130200a9afaf2487f7dce00ad6d6ed2077dc4b00a77d421bd9689f700ab26fc4b4ef6dc700a3f2df96d04aa3a00a7221f088e3ff57009f3ef704df95933009d915a5a8388f500093cc49a6161d857⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,108239,0xa3918ce2f5dccdf00a39e74f6ea523e700000000000000000009fbe7a5f704d0a500a103c5f5cb773bc0000000000000000000990bcf898f4f728009b0c043c46b24fa00ad647d8923df97c00a7b0c3410d07e4f00ab9afdf4339d53d00a5dfac05a48cf2d00a99969ed108526400a3a774b21c5885a00a750cf247acabb700a11c23c79a82a1c00a36c88de794d3fc009b8229e7434a1530099f2255dc2f6afe009113ed894e98c47⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨297,108409,0x9fd5a79c2c94ea00000000000000000000000000000000000009d1d6432d2ed57900000000000000000000000000000000000095ac9e77b20bf7500a993e7b7818f6c000a3e6b9c13bd197500a7d1cf78b31a3eb00a30e462088afecc00a5d292852062a83009fe11baf30c960200a384ba01fc1acfd009d42fa605d330db009fadc38333662ea009786ddcc6f0a072009724901c325ba77008d2400a8a38b0c8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨371,108541,0xa5cf5bfa5bd873900a115108153e987500a50ab8ca700f53b009f33125e9e931b200a309fcb1fcd12eb009d0f2b33fe431a5009fb3bde8ed712f400995a9261c190bdb009bc73297463bcd0009350cd94ca1210d0093298ef30ce6127008907c629e8a4749⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,109602,0x9914a9e77f0289200991e426050129ff0099248fb77bb030c00951d1ce02865d4300954e1ec592f06b100956a0b4092fbc125a8d070ef8717c8d2008f34f190edbbc59008f9d34112fe891100a30b02d410125df009d3b37547db61c100a12f80a5d251126009b580362241efad009f2836668a71306009928dadff3dc473009bd35a1bbad2aaf00957bc36bef00ffd0097c212285bfb259008fdd02e03a4d07c008f3b33e0b68501400855f47b8250ba26⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨250,110500,0x9538dcdff706438009542ebd5cf7219800000000000000000009155fc5fa06a4ae00918d88fb76b8cc90000000000000000000899f9f3e50b01ea008b97d5d1639291d009f2cb1462c82d8e00995f56f5af3f350009d539bc56b593e300977d7811b109bba009b4b6a991c3ccb7009549ef4721b13c800990b48b72c023be0091b294a8f18ac3c00951c5fa74010b9e008d23da96fdb1f17008b8c2b4dc58765e0081aa94256cad87b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨270,110518,0x916f1827427f7980000000000000000000000000000000000008db7ea978a4ffa0000000000000000000000000000000000000874eefde9a5d248009b53e09e435601000958ab7489f51e7000998097fc3bcfd4b0093ae2862637d1ea00977a280ba01607100917804e44ef30d6009535ad9d7537da8008df13221bf45594009151c58cbaf6d0400892be59d9e600df0087d4dbfc1a8d65f007dc8a6e25c33f45⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,110500,0x9785ef62cb0d9640091c1f3cb1f710720095b91f14b0b6d1e008fea24c0ef4c2170093b0a860fa9a06d008daa12ccfcdf12d00915d38c9f1ac22a008b0d2ac4fc8672e008d6982bcc32f76e0085084a0fa18a0340083dca19eefd93f60079855b3a4afc08b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111144,0x89babd1520989a10089c92c3c17862e20089d2ce318c6620a0085cfc718c6e7d3100870c999f43b555d0087215a8c23c6dc8007db5993822c48f0008105ac2815e8dac008151f6beade6a9e0093bd5606f07a1a9008f0054d54de5a030091f37121ff442f7008d1418840cbd4c2008fe23ff9adebb400089d92f3a8cc2e1f008d799d52ec9c17e00872e657670ab75e00896e0ce5880f87400818259ee4115c28007fdaed9366a245b00771865609aae07a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,111427,0x85e8fe6a0d8c80f0085f87be3ad066ce0000000000000000000830ab08b2f2653800833564059ad3b02000000000000000000079f3bdcad540589007d31909ea272c3e008fe4e3646726559008b16585b2548058008f0f3f6d7523e8d00892b756558aa420008d06b7c154eab990087019041ca9dcff0089a4f940e1956a100835166b2d9623d60085bcc43bae1e46f007db99dd00a34d08007b871973edb413c006d872e9ddec5f78⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,111168,0x830d81af097c84b0000000000000000000000000000000000007f3781154267d44000000000000000000000000000000000000770ade31681f6f2008d01ee282b17cac0087280d119896e30008b2171720f75aa400853fd44ddc0e99e008919d0e8b7574430083143dc281756130085c671ca44a5184007f636e47667432b0081dad931ec2bb1b00796dfbbcd58cb0300733582373a2b34e0065ae947772b9c2e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111312,0x8912806faec2cb600833ae1ff598950a008732d6def6389960081522f5f53b904100852701859a40464007f1dbcbabc6bd990081c989d56f8d4ed007b4d3b779e9c8f6007da38a284bffc3d00733818d6067271f0069b11f96bf1cf1900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113017,0x79e62a1a8b649c5007b004b1fb8b704b007b07c6106815ed20075721a6713605c30075e3a3d2103cc7100770dc4a2a85c5fe006981a3ddca14bb8006dd794755dd2fc5006f42ca4859737c000851c8940014ff9d007f444a985c8d94000833722faee4c7d5007d529ae8a21d5d700811dd120bfe8270007b0cdedd8fe23b2007d941800e33dc4300771f6ca5619698000791bb0e8aaf8594006f763960b460bd10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115549,0x75bd04a3c623f660075d3bc6feb313d400000000000000000007145f125288eb7a0071b12282a982f05000000000000000000065227b0069478ad0069e6474a3d2e0ff008114a14bbce9e66007b384b5d25e2905007f2724a6ceb72ca00793d2a369634772007d06c7839728b800075e2cbe8781759f00796b75a5ad375700071f32c6c07a9444007516fdbe722a99b006b81e36346673aa0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117403,0x7199f53ad16708a0000000000000000000000000000000000006d4a9c46f8c9f44000000000000000000000000000000000000612b88cdd796cae007bfff0502b9b53800771efb09754b7ef007b0cbd0a3e8f75500751e85e5fde88730077d663549c595e90071aae62a30982b100754297ed8f7c282006da979f26c17dc1007104051d2f71d94006722aad9406bb050000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118681,0x77cb101f0a14be10073001f7ce49be300075dc34c923c0316006ff8835ed76672f007399741d48b1810006d6df2e4d80dc2c00710fccbd1b6cacb006943a43582a85e3006b967413c1a7cae005d66162410146960000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3550751928950593359621208984895911758980036501764769023852820

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K1N46
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
