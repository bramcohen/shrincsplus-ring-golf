import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,56,26⟩
def factors := Factors.ofNum 4291 5303 4473

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34d1917bca7bb900d34d1917bca7bb90000000000000000000d54d1917bca7bb900d54d1917bca7bb90000000000000000000d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨62,65538,0xd5ce330ba876489000000000000000000000000000000000000d72ce8a50346a9e000000000000000000000000000000000000d75e1619649b37600d90cda18d1619f500d5054582d8dd9d500d966d7fd97e694000d55cdd985145cc700d9de63ff02e46f500d5ceb4c185ac6bb00db3ded28c3f8c8700d72e8b7c98e47e000db9e3ff0c0b0c1500d76a361a90b4c7900dbb660f6cfa2feb00d1a9eb9c32f9aa8000000000000000000000000000000000000d72718b32f261ae000000000000000000000000000000000000d780017b90d1e28000000000000000000000000000000000000d7bdade13aabfb700d57bc0d5eafe6e900d54dd2114ed12cf00d5fad294017637b00d5bda1435a3a90300d751b011f4205a600d7276caaa170fe600d7c03b14ab4573800d7821fbf8d9668c00d92210385299bc200d7cd6090bf3454000d91eddc627fa80600d1d537ae2b675b3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨169,65538,0xd7a20af21e3c2be00d7593751a30326900d7c66530510b40800d77434d15a465ce00d7da709de5fd67e00d77958efbb2cbff00d7cae42ffda267000d75349ebbc12fed00d76338cb9fcc54400d56b189b310c2cb00d33e8df84ecb10100cf3c528f0ffb316⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69179,0xd5e4f9cd0135fe800d5eba6f6c665e3500d5f0097e5271c3000d52127e35ba228e00d5392503547cab800d546d024667c85100cf388127f057af000d16b57ebdd0a33700d1dbbe0f0dea3eb00db840fc57f0543500d75356729f115ec00db6589e093e75ea00d733c5ae24f7dc100db31c19898c5da900d5f30643e83fe9500d9ce57feed1f8b000d54f7c906874a0e00d90657351a222b600d31044090331de700d331f3635c7797200c93a5d517b3f16c00d5e25249504600500d5e8ff731575e5200d5ed61faa181c4d00d51f299d3c9391400d53726bd356e13f00d544d1de476ded700cf2f72fced5607c00d166d0d65b895fe00d1d736f98c696b200d918208d0f512f900d751a8d7284876700d902e1ed70802ce00d732390cfd2b6f100d7bc0e16ea1c86400d5f05ec0374feb200d7511b4625654b900d54d7e4a496609400d57f383b7e58a3b00d30e007e427174a00cf9d20ed0d719da00c9286bd33c6df40⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨591,76526,0xd3d4d055754ecdc00d3dbb1def0703780000000000000000000d1e4cb0585b9e8400d305fd126e573220000000000000000000cbbe3a0da2df64000cdd1dbfde00a62300d9f1acdcbc770fa00d5a3e337090007a00d99c37323f60fd100d5548352cb520ec00d937cbfb6f72ef800d3e0704e65165bd00d79ab34fd98de0c00d312dc4c8e1bc3e00d58628dbcb84fd200cf4a95c1de0721100cda6928ee0d89ee00c56eacd06a39ef70000000000000000000d3ceef1678999da00d3d5c8c49887e6c0000000000000000000d1dca1cfa9e458200d301d40329741010000000000000000000cb9def3743b85a800cdc0518e30b852900d769babed014cb600d59f7781299747e00d72cca9fd058cda00d550bf331bd5b6500d5c867c4e9bbb4600d3da81d9ba5a6f300d52df539b67376b00d30ea6427e1acb300d31fcb01ed168d700cf41634a50db97c00cb2cdb31755c7b200c52d7e97d0a3586⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨480,81806,0xd17cf5b31137ade000000000000000000000000000000000000cf66b775579a4e2000000000000000000000000000000000000c96fd6988cd1b2200d7e7d987bfb441500d39189ee4e4708800d778a99a33983d000d32e37de0c3286f00d7059d7bd80613e00d18204ffd1a218400d536032feb02fe300cf811d3d8bcdce600d1f77d90dcc1d0b00cb55e40ff864fca00c9f46b83590360500c16249865fdf64a000000000000000000000000000000000000d17430249c631fc000000000000000000000000000000000000cf5b4672a6d5cda000000000000000000000000000000000000c9488de21f6001800d5643736e9c16d600d38a53df83267c200d5144b0a179324d00d32850fc933525300d38121daaa6117900d179320659f3d4500d1caf7d46805af400cf756866f272cfa00cf76d9f9530ad5d00cb3ff0b49e5829100c767ca01ccd9c4e00c1217e1dcf546ed⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨458,86061,0xd3256c455b9084100d13a1b7bcebf7b700d1af6e11d85760900cfbc35a8c0cf44000d11866b2905c68300cf02a753995fda000cf3036d59c05d4100cbbcb234c10e06100cba9ded9b074e7000c701df8c732780700c388780910ea0d400bbc6828202902cb⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨317,89949,0xcb280302a8361e100cb312a1c192285900cb372cfd8baecef00c77442e127bc79300c7b324dffab3dbb00c7d6f94b0753ea56ebf7ec43720f32ac00c1d93cb87bc456200c33c71f0dc6c44f00d314c1f62805d2a00cdb6bdcf3acecef00d1800fc33d6d25900cd25861583b7cb100cfce423afb7e53400cb3b456b6411ee900cdc0cbbb030e71d00c7edb5c7de6b6cc00cb03089cefb1a5400c36d4cafad0073d00c19539d65383fb100b9411f069612b4e00cb28bcc5386429a00cb31e3dea95091300cb37e6c01bdcda800c77596b0dd162ed00c7b478afb00d91500c7d84d1abcad9ff6ebf866d23a8de80100c1dbba3e48172e100c33db0b3c295b1000d16895303e767cb00cdb7a4e0663cb4b00cff7838ff9b0ccd00cd26233d1737c8100cf30a3fe722d79600cb3bff2df43ffa200cd2af348bbef24d00c7ef099793c522600c9620798a00c07b00c36e8b729329dfd00c11186a71f695d600b9447331592e6e3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨432,92890,0xc75dd10f6881a3000c768274f748c3a10000000000000000000c3c5d8c724d140800c506d1c0f5c3dd40000000000000000000bd3b2b8df0361cd00bf3e64f23e8ea9e00cf5e4a03398315e00cb1208edf56641b00cdd6b9edcb8441600c9629405485c42f00cd12342cd8403f900c76f596c739e1a300cb06d41df9eba0d00c51ebffabe8ded200c7498c13f4a49d700bfc510beb05e47300bf11f4017b03d0700b59dcc47887b0790000000000000000000c75f5b5bf04f00600c769b5e7ae76d080000000000000000000c3c804e9c36f7d300c507f5715a7238d0000000000000000000bd3b84064fb5b9200bf3fa1aa96fe27600cdc96cd7583c0a600cb132df52980f9300cd354fb4047ea4700c96410412c4d1e600cb6a0ae3bb4281c00c770eaf1e4aa32900c95dee247bbc4f600c51fec4fea7056b00c5bd12f6d74b1a000bfc6898de99618800bd74465607d75f900b593eb1434c2280⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨453,94203,0xc3a3968a4601281000000000000000000000000000000000000c127bb9cc8e9aaa000000000000000000000000000000000000bb08d1f78fa088700cba34dbbbc6b25c00c7461ea60b8a19500cb164c3b055059700c5a12ad5d673bd200c941786659d807100c3ad34a4545aaec00c734ba9d7ca9a3d00c14d0c74793f6b000c38b00a7445b5da00bbdbf6b5b88740c00bb4d46f0f7e390800b1d479d077195a0000000000000000000000000000000000000c3adbe6d4a83c14000000000000000000000000000000000000c1307163d816cfd000000000000000000000000000000000000bb190ca8285d23d00cde11557bd960f200c74d513898546e800cd3f4d465780c8200c5aa6c3f6635ab200cb70d5dbae64d3a00c3b764727f7906900c962377c60dfc2700c155da2882f67e700c5c533a7e975b3f00bbed6d2d463de1200bd7e61bcc8e99ff00b1d116cd159a8c6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨999,94710,0xcb1a59561a5cbd100c38de3fe2397bed00c974b8a4b61dd2000c1fadadb34e839f00c7ab2d2c2225d1400c103350c802121000c59357af5ec8d6300bd85b27aa95be8600c1eb1ce566dc0fe00b7e172bec3a4bbb00b99b62349b651cb00af04932ecc3473d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨582,100773,0xbd404e2eeefe62b00bd4ad9e13dfd58a00bd51c6f69b4f18000b97866e5752f21c00b9b4e11a619510900b9d756a739e6b006eb1db4e2ce5417bc00b3e9121d606f27500b54299d06dd683c00c5babfa1cac2cdc00c12d5af6528eb6300c512435ed34f9f500bf6736f8179185500c325da211f7d04700bd567ef40445c0d00c1017959d306c8700b9ed347e1dcc22100bd1da9a6abd601f00b57260a6d35a95e00b50be09d590c4e800ab7b4841a8f43fa⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨305,101902,0xb97e419551e1b1500b989afb06f007900000000000000000000b5dce5bd9ceadb000b711b55666787d70000000000000000000af698ad8e2a74f400b14c23eea9a6ec400c30a1e57475e4ba00bd638f1f3651f8700c146ad6413bdf0b00bba4a58cf422fee00bf5d546f19b02aa00b991a670382e60300bd38438c7400e1300b72930e90b9f55300b97a909a4042fd400b1d25120a69f25b00b156655aaf6bd6b00a7c1cdf54855862⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨360,102046,0xb5d7e0a94ac66be000000000000000000000000000000000000b33f8e71b4d8966000000000000000000000000000000000000ad27223ead9bf1000bf3eb0619ebab7500b9a66eaf592f59a00bd877583ce00ae300b7f4f30b773dfcb00bba50b48cc29a5b00b5e270c543f2b7b00b97cc39d1d5c92500b365006f73437be00b5d3d92c96ffe3300adf3ff3fab0d32800ad9027ba232477500a3e5ec0a0707e34⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨439,102218,0xbb83bb71789185f00b5fd2bca4e8d04900b9db27b12e2b4b100b52d153f5eabd6100b7fc60e6c14b38700b31f732346e2b3700b5c389edfe2b0fa00af961bf7676bf2800b30651c51c690f600a9d9ff3a707459f00a9b3b25c37fc376009fcffe0054d01e1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,103299,0xaf37ed884a38b1800af42197db8cfbfe00af48c7b25b794c000ab670da57eda0d500aba07acc22596f600abc1335008e7de26ea3a04990b20788100a5c3862e3158e4300a72b206b021c54700b7da647aa4b2dca00b332e37baecd2d900b71ed07a74b79c600b1653bfb377f17500b52c5b552f2184f00af4d54d92c700f500b30184d596b875400abd5f6bfb3c40d700af17909762de13500a75806bf35a3d0f00a5f2d8b14642e20009d4bb9d90115fd8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨266,104174,0xab75599ad05b77a00ab807197c5ce45a0000000000000000000a7c8634ce33231400a905bd93caa5b1e0000000000000000000a15560b45f42b8c00a3366400ec27f9e00b51b0cd5e45df2e00af6a497e5cad4cd00b353ff3645ee5ec00ada37483863b2c300b163e41c279757d00ab882c1133a36c200af376a0fd82041000a91c148e5b1103c00ab7140c34e5829300a3b3b96e1acb28200a34c7ff0538d8430099a719f561a14b9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨327,104222,0xa7ce135406d0117000000000000000000000000000000000000a532f0cc2fcc1970000000000000000000000000000000000009f1ad99ac82f94c00b1530d39c3868fd00abaf1ab2ff938a600af97d8bf21ee02200a9f4aa7e82e1da800adada867497e27100a7d85d4e989fc8f00ab7ca1c0dce0cea00a556a262d1aec5000a7ca878d5671bda009fd8a60d4c72658009f8ee98009157b40095d3c54b5e601ef⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104327,0xad9cb2705dff9d100a90434f2d13bdf200abefa1dff16b47800a72d9a3916fcf9200ab03f19cb77af4800a51a6ba1608103000a7c51ab9e19ac9500a18836622f21d5000a50328cc17cd39b009bc9d368144d6b7009bb639fc55296dc0091a4c25eb27eb5c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105008,0xa1371140bb4be3400a140a2906aa4ee000a147051c805cadf009d69aab6b4557ad009d9f28f6f4eaba3009dbd669b957979b00959d1788c89fa820097d653a7283fed800992d3e26bbdc0ad00a9f20a475c4f77400a539302e648e95c00a9285478575b6eb00a366d331cc487f500a7320c59342e9c100a14b3f8f47bc29700a50370357ad9445009dd067daa18f93200a119b8b7cfc4a450099572740a8e60bc0097cd116b27d87e1008f33bbda606bb07⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105280,0x9d68f73117e8ec9009d73a0713ea5604000000000000000000099b52d4aea3ebd00099f53611b0d5b10000000000000000000091eee06d12e4d3500951a9a38baecb5300a71d166dbf314ff00a16596aca5c830d00a55264c6f0adcf7009f992a3cb599cbe00a35e725340d5ae7009d7af12b5ec54e400a12f6f3f2121a2f009b0f95333d76df1009d62ea70e03b39b009591fc34f87463600939058df78bc6f70087050f1953606ef⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105075,0x999ddf667f4fd000000000000000000000000000000000000009706c8c1c0a96590000000000000000000000000000000000008f0d48c632809e900a33d267356f630d009d8da9a0370979900a1795b89ae39be4009bc88510855ebfe009f88329aa4c4f580099a781282ab1104009d544cebb2508c90097289ce5a16424b0099848fa880c0f2f009155b2b6a099e8b008b782e874510e91007f469cfc82565f1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105362,0x9f5fd409d643f5a0099b89cb1fbb0845009da025f71c217bc0097f5a83caf5fc68009ba9a2cf6c4660f0095c5503f87c3d6d009961559740db07900931eb9dedd9018300955f1c40c7173fc008b3bcb3e4619d7000832eb6926c04b4e00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107202,0x918dde842776c630091a2d41242c79820091aeb210e7cff11008d487ea9d9964c1008daa2faea340a6c008dda48174b2a2c6008186354961483ec0085dd2a7bd9d0b590087469d1dab0de0f009b79d0492c37d660095d5b65c1de2de50099b41f463bdfa7b0095034a73e65172a0097a8f8763cb73770091b6c8181059426009540bbca82294f1008df8aa7a4c3a3e9008fec0d1a766cc2200877aa82e19e4bae0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109811,0x8d74f1e6e48ea66008d8748e3cbe1e080000000000000000000892a5d70b4544c1008987700f181e75b00000000000000000007d25ebdbc90d2ea0081ec09e32f46bbb00977a1fe7fe763210091d14c896a4f9bd0095a9054db2b9d93008ff2987df43cedc0093907c3448be779008d9372d94be637f00912713e2fd8fa5c0089c0ca63d111283008bed7692b6efcb4008386758f7d2767f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111680,0x895f42974b032ba0000000000000000000000000000000000008534e14054296a1000000000000000000000000000000000000792f151dc07a54b009366bfe7578ad88008db6403672255a700918c725cf7dfc27008bcd4448b7ae701008f6eeb882f3754f00896d2e0c081190a008d0be450e62607e0085880f8f15051970087d2df7c515a490007f261c45b7be0a50000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112942,0x8f494dbc4791c0e008990510f83aab04008d6766dbc43640000879f7369debfa68008b4694d901c7d180085400bd548060850087cccdce976c8210081317b42351fb040083706076d33124700756a5401d733cdf0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 19585675210221665494155869607220060039873348686454722167712594968

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
