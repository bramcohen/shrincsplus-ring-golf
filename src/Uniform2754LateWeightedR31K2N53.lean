import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,53,31⟩
def factors := Factors.ofNum 4808 7882 5322

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3ef17d3d22a03d00d3ef17d3d22a03d00d3ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨228,65538,0xd5cc7d649dfbb1f00d5cd3bc81267cb80000000000000000000d729a3b3294dfd700d72c37bf2e44b690000000000000000000d749213f748adec00d75cf114f15121c00d90c4625e837b4400d504bb064b0b22c00d966146025fa33a00d55c265dff091e300d9dd5c63e0ac14100d5cdbd7def9deea00db3d3192b4d5ec900d72dda96c3e28ab00db9d0d37c08b9bf00d76911161d6ab1e00dbb3d62d506999500d19619c3f1ddb290000000000000000000d7b54f858be9b9200d7b606b49cddfb80000000000000000000d91a76c30486d3000d91cf1d4d50d7600000000000000000000d9375b35bdb794800d94a6b1dd65516e00d7199cc51db693b00d5ef83b02744ac100d777d9b31207cdc00d74abf19ea3b19c00d7f4d58ab536c5000d7b68381e84522400d94c5708438e05900d91e84d2e231e1200d9addf30f15949a00d95615a8f7136f600d9a7b5927f7e7f000d34ce8b69ebd5e6⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨295,65538,0xd72a6c9c9c04c20000000000000000000000000000000000000d7090a527b3ee0f000000000000000000000000000000000000d3ef96ca24da82000db29d245389ea0e00d711ba12f6027fd00db434f9eef0acb700d7272eb24c0f58700db510370775d0a900d72b5e3959c28bd00db44f5733d92f8700d70d49dfbf1207a00d9f704d92a0970600d521fe3beaa084e00d5d56525e8cbc0600cdfca7d61102051000000000000000000000000000000000000d91b5edaccbc457000000000000000000000000000000000000d7f6c2040ee7de1000000000000000000000000000000000000d5d17bca535fd2c00d93c6835264884700d9041d6cfb802ca00d957f6943808eec00d91870157dff1e600d9671de29eb925500d91c4752ec0bf0b00d95b24022d15c1d00d7feeecf458c10500d90c43068a569e400d71157ef8094bca00d3dbb6123db509b00cfd296e7fc52ec2⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨344,69188,0xd949c7dd1c0de5000d900cf26f8ef2b900d9312d62328812600d7d2804e75163d400d90679416a8aac400d77b40b5bff034000d790fced695d16500d5fff639a287f2200d5cba812260de6500d38282eeeee281400d1199b7b601067200cb69c00cb9bca27⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨346,76555,0xd55e25a84cc05a700d564db73662006d00d56943a5f850b7800d3581cd88e746ea00d37c4f5a3c3a42b00d390ef48103519900cd0c5ad79d694db00cf629f9e1b4776000cfda45576acea5d00db7bde81f46bdcf00d7407f7b8e4059f00db3a2f9227e793b00d7036350e34539600d9d967a897e2df100d56c444820ca92900d934f6962a3359700d39e05bc30e32f000d7221347924c40800d111bf7e632597800cfa32411738869300c72c63fc2540fa300d55dece9c917de600d564a2b4e2778ab00d5690ae774a83b500d357d3d9795571600d37c065b271b45700d390a648fb161c600cd0b4f15d0973a700cf6219bd34de6c500cfd9bf7684659c300d99a6572328e6dd00d74051c2ec3322400d954cdb840a619900d7033d9fab27e1d00d9019912903433f00d56c0b899d2216700d751fb1279c447600d39dbcbd1bc431c00d53efede586a14300d1117c8deff112b00cdb1793dfa310be00c72af5b25fe318b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨505,81745,0xd3204b7e4f0c62900d3259f95bfc45dd0000000000000000000d107fba6eb1c7e300d121d99a5eaa47f0000000000000000000c9b640c49a9fe9c00cbd39f9fdb6e7ef00d97414416322a0c00d5324fb62382e4500d91f96e721db57b00d3cde8a49aee7f700d7915fb54bb8af200d3294f50cf1400d00d5e30e83acb4f4e00d132ed75326c5b000d39d5616345494200cd4ebbf9f8a97ae00cbae0cf3496be2400c373c9f61767ab10000000000000000000d31fba5912e939100d3250dc88d48ed40000000000000000000d1070ced91948e400d120e7f3f1a1b230000000000000000000c9ac3fb8986150500cbce75dd3790a8000d793cff2bd4ffda00d531eb5b768f16f00d7398358381d9a100d3cd3bc7a0c030600d5b6ef09ee1d83400d328bd112e1c91800d509776ff97c98800d131f9f36f25b8f00d1c893117d396af00cd4c1a7a46ddf9800c9cedf74a22759100c34891a973c4608⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨531,85241,0xcfaf97c3b61f07d000000000000000000000000000000000000cd7c44a05a2f953000000000000000000000000000000000000c779d1319e2f5ba00d7372a6c785098500d1f825f020bff3f00d5cc49ee07fc45800d16ab40abd0c39700d53062bd2172e5900cfb640679bea67100d3566e60df7f47700cd9c44d8ba7d43a00d1079f02709a5d600c95dbfba69f25a300c907c185f2c768200bf7c86dc3b5f75c000000000000000000000000000000000000cfad745d759dd11000000000000000000000000000000000000cd78d886be622d9000000000000000000000000000000000000c768e382e459e7e00d552b010c1587c300d1f6bce68fe73bd00d3f773007e5fef400d16972accc4851800d34e11655debfe000cfb41a753a6aa2500d179fe963e87c9900cd98ca80488676a00cf24ecb58633ac400c954b8edb56b61b00c71bfebacde3be200bf4b8d68c3b7e6f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨505,88134,0xd1fceb50c021cdd00cf72d2d67150ec000d16cda9fc4d549100cdff9fbe014c03400cfccfb7138506e600cd21960952de92a00cde606f56cfd8c300c9e573de44ce96f00cb4c2645891afa800c52398fc37ac26c00c33fe16f8765cad00bb2913adfa052e1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨391,91057,0xc94844c9fa4e52500c9528419abfcf4400c9593f041ff6aa500c59f8f79551c09300c5e434daa1ce95700c705a8f68f57d9268bdd91c885ef2e6700c1127071b0f51fd00c16cb490eac3e7500d13ba313ecd016600cbf205726e7e3ca00cfb0f44e2582ad200cb4948141a51ae400cf01a7bd2ee8ac300c95dd4d3becac4d00cbf151783ff8c3000c71211ee711803100c9235e66fb79eaa00c1a3f2edd64ad3000c1006045f467fc200b7a08493655d9c300c94aeddb31259a700c9552d2ae2d43c800c95be81556cdf2900c5a46929b2c620100c5e90e8aff78ac700c70815cebe2ce4968bdf4ceaa0e9846700c11722ea78febb700c1716709b2cd82f00d10643e3a95734f00cbf5662f794a4c600cf69fd7f447273e00cb4b8dd3c64022400cdb1147cb8bb88200c9607de4f5a20d000cba649333fb9adc00c7147ec69fed0e900c7fa93dcaa0e6eb00c1a8a5669e546ea00bfb90beb6b85f2500b7ae5fb3e4623e0⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨471,93298,0xc5874c81b816f2600c592cc9d792631d0000000000000000000c30251222a2ed5000c329deec50a31bd0000000000000000000bb814d38ee2fafe00bd778a9109a8c4d00cd891f1d93ed26200c9331117949ea6400cd07449b2e4a3d300c78c34b9ce8f49600cb325d9a1e1698100c59ace599b4e4d000c92703d3af13f3600c3443a67e4c227b00c578df51fdcd2bb00bf088f7208afffb00bd558a3012d23e500b50af45aa7e93310000000000000000000c597a0a69c88f6100c5a330824552afa0000000000000000000c310fb73f7fa28500c338bb041bde1980000000000000000000bbcb76c2a08f9ff00bd9874529cafa1200d11f672777ad57f00c93dfaedbb9309000cf80f080261eec800c79a9c49c42a09900cdbff47c681e69300c5ab3cf95070aca00cbaf5bc873eddbc00c35336154c21fe800c9138603c93487100bf1975a970ccf2700bff3629d6a8508a00b527c4f0aa83362⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1033,94149,0xc1dc2a6deb32239000000000000000000000000000000000000bf5628a53cda582000000000000000000000000000000000000b945e3299f5c4c100c9d7045ad475aa200c56e85828e9d0db00c93927fa21e3dd300c3d605548a7974000c76b55bcf80903300c1e6e6294b86cc300c5602dd922015d200bf7fb2a6099d28100c1cb6f3a342bc8c00bb1c470352e5e4400b99e9187d6ea80e00b114b5f21149618000000000000000000000000000000000000c301ae9963e9a32000000000000000000000000000000000000bf7c4830a331193000000000000000000000000000000000000b9a8ec51a1df22200cd5859c7076325900c587635c2b2008c00cbc9e243ebad7c800c3f79f66c72ea3700cb09a0666eb556d00c3073085ac18d2800c9017884c5c44f400bfa6b4ec2a1359d00c54fe208e53422800bb4ef06263f069c00bd2f1514f736e0d00b1896fdf46d56a7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1122,94402,0xc99867cebf4788000c1e1337805432a100c90ebc2d54389ba00c135f185d73b32900c73880dfcdacd6f00bf44030cb68460800c52a7659766a92a00bbfd77b4afdba6200c172f95cebda82400b76cda4c60c520300b93ff6c5948143b00adabaae093647b0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨617,106777,0xbd1222e02fde7ec00bd1b68869017cb000bd217f78939a56d00b93bd28beb1825d00b96d746805f813200b989bc082ad364a68b196799a0e9eb6c00b39bce26a1942fc00b51030b91422d9400c5bde8ed0792f7800c11e895aa3b234900c5057f95938552600bf43a26a7b8c0a600c30a26a31eeeb6900bd25a591ee1629500bfc0e20aa294c1c00b99bae09e73220c00bbeea47bcaa0c7700b538c249d95459300b3cf3e5a016bc0300ab3302d4a1539ca⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨281,105523,0xb946c2f59fa3b1f00b950a35c94198f90000000000000000000b5932ef7001879e00b5cd9c8e266ef660000000000000000000af2c83b6af11f5f00b113e8863d9a78a00c1fba13495592b000bd42fe8f6fc3a3600c12d64064ebee8100bb71f5525692b6400bf38ba1c548aab500b95785b28df596f00bd11763ec8f163400b5f481c1ecff53f00b94851ecb04172300b185837defafd5800b11e7f49d56350800a763697b18af724⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨334,104595,0xb5945c64e1aa40d000000000000000000000000000000000000b30dce72af8bcd7000000000000000000000000000000000000abe1d8d0e8dba7000bf2a08a18abe22300b97a1adab9532db00bd6580ca15a9de400b7b6299e495043700bb783d341fc566a00b59d6eb1d9131cc00b94e031d003255200b32d0947f30409400b593951480abfaf00ad9b04779dd3e5200ad4aa0fe51b0e5500a37750976ea4596⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨421,104388,0xbb685a9597947a900b5c5e283e8250a400b9b087da189c2e700b506f1b3efc2d4700b7c579e198d182000b1ec13e6809943400b58aa9f752f470a00af54523b73dc92900b1bf634f319122b00a97e13e9ca7037c00a95c06d739190b2009f5d2e1105b53df⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨301,105454,0xaf091147e9d6e6100af11c61afafe70b00af177deefde261900ab2834c7df8547e00ab585467e3336ba00ab73bff5c8b3c4168a33ebff19b58d9600a56514cd310e0ae00a5db5b2c0142ce000b7b6ed966b1827800b3107eaf072960a00b703e1859f036ff00b13698b440b20fd00b50a535f08715bc00af1b633ada03e2300b1be05a93111f7800ab85265149c4e4900add533fa58bf92700a711dee4adbce2b00a582923bd96cf87009bdda1d42d4d78c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨267,106448,0xab39e163b77470300ab4354db0f1e9090000000000000000000a77302fe27cdc3200a7aadc56984830a0000000000000000000a1014324c430c0900a1e1b75b65302ff00b5044af3db7a71d00af3f9af52e77e9300b331d07d91a3a6e00ad69cc51b5562f800b138a52882739db00ab49ea8c7a4d57b00af0a7ec39862d2e00a7d0106af37846400ab31b05f440936b00a3553cef252c69200a1f57d323509da4009928d3f4a9e1b5f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨298,106617,0xa77f948e76e78dd000000000000000000000000000000000000a3ec1c43a192c190000000000000000000000000000000000009da4dde9bac311d00b134f31d85c141500ab78aabab3bb74c00af6b0cf342ca95d00a9ab1e3f3a370bd00ad74f3fa86d366600a78847a159ef9c100ab4143fbbce698400a5138a75695d4f000a775a4b13d5628c009f694dfc24a47a4009f2e5165c4b893b0095478cceea10448⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨398,106799,0xad731312eba83d300a7c0dc9353f946f00abb3020163534bc00a5fb8845a08a0e200a9bc7003023fac400a3cdee7c3545e0800a777f7350d1a5c500a1357b2d3e0373800a39d8da36f63964009b518ca1ecd30b5009b3fc414b499131009135b7ee80d2f8d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨280,107903,0x9fee6d7c393e51e009ffec60b994d9d800a104c12c1e09857009d0d9d59dff1fd0009d396090f399257009d5250015f774b4689521384f0173a1000973f51fafccec4b0097a7cf9f6a5330e00a9bf9c372fbfe8200a50b01969fc388e00a902ee3c94dad6d00a32935f723ef0f100a702f5b9a0ea7e000a108695f0df251300a3a6f89adb3b758009d6222b4fa5a4f1009fb26d3f12f38280097e7c2a05d948f30097676055c11c819008dac8fbddbc5ff0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨248,108782,0x9d244c589f5d209009d2d2207610942300000000000000000009952ac3b77309460099857b17f241380000000000000000000091d6b79be612fc50093b2d835b98b82b00a70764266ffb6fb00a137115e7e9078900a52ed216d3cc5f0009f5887258c82c6400a32edc9baebb302009d3349f030619e0009ff94f7eb6a97380099a7535cfb6fbe3009d1c2a9ede48b4c009532778752373690093d5063f7b09cf0008b0ca5ae3838f42⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨273,108791,0x9965a9317f1962f00000000000000000000000000000000000095c333f4efd34490000000000000000000000000000000000008f8327293dff8d800a33741890aacfe8009d6d63eec5fdbb900a166837be587f0f009b96210783fb512009f69135bafc0c2e00996dc68ad7022c0009d31394b1ccaef30095f8e8f0d585ae700995d52df1ff224f0091484c3a6c9f27400911de75d95c603a00872cb01d2d194e6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108823,0x9f75327650d235a0099b32e7f462025f009dad7a25d684c450097e31dc7ede1dc0009baf01da1ed8d3a0095b0289266b4a94009966aa293cbbdb800931d75f4142552f009585c58f86e4ec5008d37ce2f748e23e008d30af2a60411ff00830a2990b0537e8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,109499,0x91d5e7f5da7d2b50091e48be2b2f56cf0091ee510ff894048008f0353289b3c0cf008f2a42220178782008f4044ab590ffbe00871438e22d6770e00893dc2c5baada57008997c4bb1c0cd74009bbcc46235caf52009702ab288b195e30099fb4af5f229e1b00951be85ad2f29890097f55071bd4b10b0091f4c96b871bb3000959593c9b63a071008f4e19b399ca5310091a14dcaa852ffb0089d0dafcb83506400893bfd9428bebf4007f8323adbfeea2c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109775,0x8f18700bba36ca4008f2086c38fca22d00000000000000000008b4a890beca1785008b78d7d7bf09a5d000000000000000000083c24401bd4c4090085b8d1c41c904d00099026cafb156ff400932c459905ba155009726a9331ec4bc300914a025a27ae28d0095253a3a3cba56b008f26140b2503f100091e856f841aa9fd008b9730fca7a074b008f14df47387a9b800872d7c074bc8e290085aa3b54234b183007bf4fc47f9409f7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,109169,0x8b4efcc893308ef00000000000000000000000000000000000087a6eb74e804b3f0000000000000000000000000000000000008134d776b4e14c20095278b08ae58197008f57a4703d5dc3e009352e25eee01837008d7c6408dad69ac00915474d6bdd56d2008b56647c794a648008f1f5e88ac6172c0087d889735631c9d008b481e70430105c00832c23ad1b9e9e900815fae9d877b76100739dfcb54d52ca3⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108963,0x914b8553680bc07008b8151546b5bb18008f7c0ce940a18fa0089a9f1af866a603008d7b3cb29b6e911008779d49565f21e0008b37b2f2793c1240083e54a5de5218790087424bc2d2bc6aa007d7c5fa089428c000793e4c358d65c8f006bf1cce6537ee47⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110199,0x835f349568c5b63008370acb2c98144d00837a90d3035e49a007f39d58ec9f6e99007f8c81bac6c9a8a007fb5353f8a2f8cc0073e8074d0db2de2007921a03b57ed30800798ba8acec0b717008d6d3a0ba6dceaa0087a67658c291c60008b9b794947c34e30085c8a50182ee04c00898bafbaaca27000083814e29d9c093d00872e1c950ce26d7007fceebcc4fffe58008303f2d4f1de2a70079ca584be7b8051006ff3a4694a7cf1c00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112158,0x7f615318c4ec801007f711f2d8a0e1e800000000000000000007b3cdf07caddc22007b8ea1d39a98b1300000000000000000006f6f9a90bf255cb00752aa7372a78eb000897d83e8b948d2d0083b605df06737470087a5aac0ebdd6790081cf8bb4a69d95800858c6ba23a1c972007f7b9bcb5763b2400832b80ab1ea4589007bc10fa0863a8e4007f15fb858d28eb70075d9004944871340000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113431,0x7b66356154501c8000000000000000000000000000000000000775d62b592d07bd0000000000000000000000000000000000006b7b0fc0110fc0b00857fd0221b85fbb007fb68adbc4804ee0083a38cfce77717f007dcaddc9cf694e50081862812bc36b83007b72c4e04191e33007f251daf455f4300077a959a20116a5e007b1359c54be8dfa007165087474869850000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114398,0x8179281683f8126007bad5e9876bdf72007f98128784637220079bbddde019c69d007d74cb5be59a5cf00775ce8ae72373fd007b0d149df2cccd500736430366b43f2b0075bf1aeda38299e0067c528cb2ca8c1d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 30654339937194307756665065084917876290832421937755067864126222

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
